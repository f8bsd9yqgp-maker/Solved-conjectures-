import Lean
namespace Search50
def rows : Array Nat := #[4194302,17175675901,17575018761467,1108428097336631,265945331386895,314622612492303,851959679730439,865606171929607,682834510581835,488745983289427,216289758224525,751058048189077,327049220022569,1057910992426633,232587248676977,941663699534289,572500636900625,176395505158241,604255385998497,354680778762785,166321107588929,136652194721665,221729943904646,10291739636230,990422489825338,756694063154762,253244716226954,676364479669042,636006334298194,169437761488018,502574392429922,338238664934818,664680922438306,317679068198594,652333769493548,627297721999692,398574953995340,191601079202868,375097037852884,392643784558164,1021191973525908,620368231950564,786017891387236,444449136155428,398356642841272,21691969706776,22906610967832,858857753701912,732080414175976,429965334391240]

abbrev Mask := UInt64

@[inline] def bit (i : Nat) : Mask := 1 <<< UInt64.ofNat i
@[inline] def adr (i : Nat) : Mask := UInt64.ofNat (rows[i]?.getD 0)
@[inline] def has (m : Mask) (i : Nat) : Bool := (m &&& bit i) != 0
@[inline] def erase (m : Mask) (i : Nat) : Mask := m &&& ~~~(bit i)
@[inline] def low (x : Mask) : Nat := (x &&& (0-x)).toNat.log2

@[inline] def count64 (a : Mask) : Mask :=
  let a : Mask := a - ((a >>> 1) &&& (0x5555555555555555 : Mask))
  let a : Mask := (a &&& (0x3333333333333333 : Mask)) + ((a >>> 2) &&& (0x3333333333333333 : Mask))
  let a : Mask := (a + (a >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : Mask)
  (a * (0x0101010101010101 : Mask)) >>> 56

@[inline] def count (a : Mask) : Nat := (count64 a).toNat

structure Cell where
  l : Mask
  r : Mask
  deriving Inhabited

def emit (l r : Mask) (z : List Cell) : List Cell :=
  if l == 0 || r == 0 then z else ⟨l,r⟩ :: z

def cut (u v : Nat) (lAdj rAdj : Mask) : List Cell → List Cell
  | [] => []
  | c::cs =>
    let l := erase c.l u
    let r := erase c.r v
    emit (l &&& lAdj) (r &&& rAdj)
      (emit (l &&& ~~~lAdj) (r &&& ~~~rAdj) (cut u v lAdj rAdj cs))

def dropL (u : Nat) : List Cell → List Cell
  | [] => []
  | c::cs => emit (erase c.l u) c.r (dropL u cs)

def targets (u : Nat) : List Cell → Mask
  | [] => 0
  | c::cs => (if has c.l u then c.r else 0) ||| targets u cs

structure Stat where
  cap : Nat := 0
  aCap : Nat := 0
  union : Mask := 0
  chosen : Mask := 0
  price : Nat := 10000
  off : Bool := false

def stats (anch : Nat) (group : Mask) (cs : List Cell) : Stat :=
  cs.foldl (fun s c =>
    let l := count c.l
    let r := count c.r
    let elig := if anch == 0 then c.l else c.l &&& group
    let pri := max l r * 60 + min l r
    let update := (elig != 0) && pri < s.price
    { cap := s.cap + min l r
      aCap := s.aCap + min (count (c.l &&& group)) r
      union := s.union ||| c.l
      chosen := if update then elig else s.chosen
      price := if update then pri else s.price
      off := s.off || l+r > 2 || c.l != c.r }) {}

def pickLoop (available : Mask) (fuel : Nat) (rest : Mask) (best : Nat) (k : Nat) : Nat :=
  match fuel with
  | 0 => best
  | f+1 =>
    if rest == 0 then best else
    let i := low rest
    let p := 2 * count (adr i &&& available)
    pickLoop available f (erase rest i) (if p ≥ k then i else best) (max p k)

@[inline] def pick (st : Stat) : Nat := pickLoop st.union 50 st.chosen (low st.chosen) 0

-- Returning true means "not excluded"; invalid heuristic outputs are never trusted.
def someTarget (f : Nat → Bool) (u : Nat) (preferMoving : Bool) : Nat → Mask → Bool
  | 0, r => r != 0
  | n+1, r =>
    if r == 0 then false else
    let v := if has r u && (decide (¬preferMoving) || erase r u == 0) then u
      else if preferMoving && erase r u != 0 then low (erase r u) else low r
    if v < 50 && has r v then
      f v || someTarget f u preferMoving n (erase r v)
    else true

def search (group : Mask) : Nat → Mask → Nat → Nat → Bool → List Cell → Bool
  | 0, _, need, anch, moved, _ => need == 0 && anch == 0 && moved
  | f+1, avail, need, anch, moved, cs =>
    if need == 0 then anch == 0 && moved else
    let st := stats anch group cs
    if st.cap < need || st.aCap < anch || (!moved && !st.off) then false else
    let u := pick st
    if u < 50 && has avail u then
      let av := erase avail u
      let uAdj := adr u
      let a' := if has group u then anch-1 else anch
      someTarget
        (fun v => search group f av (need-1) a' (moved || u != v) (cut u v uAdj (adr v) cs))
        u (!moved) 50 (targets u cs) ||
      search group f av need anch moved (dropL u cs)
    else true

def full : Mask := 1125899906842623
def group (g : Nat) : Mask :=
  (#[556307752208,218906044205059,290572793303204,615864761582152] : Array Mask)[g]?.getD 0

def run (g : Nat) : Bool := search (group g) 50 full 27 7 false [⟨full,full⟩]

end Search50
