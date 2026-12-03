import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace Petyuk
abbrev Vertex (n k : ℕ) := Fin n → Fin k

/-- A directed shift drops the first symbol and appends an arbitrary symbol. -/
def shift {n k : ℕ} (u v : Vertex n k) : Prop :=
  ∀ i : Fin (n-1), u ⟨i.val+1, by omega⟩ = v ⟨i.val, by omega⟩

instance {n k : ℕ} (u v : Vertex n k) : Decidable (shift u v) := inferInstanceAs (Decidable (∀ _i : Fin (n-1), _))

/-- Forget direction and remove loops. -/
def S (n k : ℕ) : SimpleGraph (Vertex n k) where
  Adj u v := u ≠ v ∧ (shift u v ∨ shift v u)
  symm := fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩
  loopless := fun _ h => h.1 rfl

instance (n k : ℕ) : DecidableRel (S n k).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (shift u v ∨ shift v u)))

def noDouble {α : Type*} [DecidableEq α] : List α → Bool
  | x :: y :: xs => decide (x ≠ y) && noDouble (y :: xs)
  | _ => true

/-- On a two-letter projection, consecutive letters must differ. -/
def alternates {α : Type*} [DecidableEq α] (w : List α) (u v : α) : Bool :=
  noDouble (w.filter (fun x => decide (x = u ∨ x = v)))

def represents {α : Type*} [DecidableEq α] (G : SimpleGraph α) (w : List α) : Prop :=
  (∀ u, u ∈ w) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ alternates w u v = true))

def wordRepresentable {α : Type*} [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∃ w : List α, represents G w

def numeral (u : Vertex 4 3) : Fin 81 :=
  ⟨27*(u 0).val + 9*(u 1).val + 3*(u 2).val + (u 3).val, by
    have h₀ := (u 0).isLt; have h₁ := (u 1).isLt; have h₂ := (u 2).isLt; have h₃ := (u 3).isLt
    omega⟩

def parse (x : Fin 81) : Vertex 4 3 :=
  fun i => ⟨(x.val / 3^(3-i.val)) % 3, Nat.mod_lt _ (by decide)⟩

theorem parse_surjective : Function.Surjective parse := by
  have h : ∀ u : Vertex 4 3, parse (numeral u) = u := by native_decide
  exact fun u => ⟨numeral u, h u⟩

def letter (c : Char) : Fin 81 := ⟨(c.toNat - 33) % 81, Nat.mod_lt _ (by decide)⟩

def witnessCode : String :=
  "fhI<d]M%U`^pL@Wo(T[.!)\\cE$AFZ+*&\"X1=0VgaS_;9kjq:n2A&BKJOPemR/M'45_>\\#<YN0K)3]'CGb" ++
  "l678h^fP(,BC$D:ZUQ1bLeg8S-[O%@4?+a,pn`6lHId.JQ/*iXoW;TYN3Vq29kjicFmEGD?=>7-H5R!\"#" ++
  "g@chL\\'$BAaopIf_MVUTWKeZ+]&02);q9F[jO4^Pk:nCG,bD(8Y5_<`6E*>Z?l!#)%/\"<X3']io9NW!-B" ++
  "=$*d7m^5:Cp,(#Y.%H@JIMK[.;1Sf\\A+RdQg`L/eb4J&1X3\"0NOa6QcGEhS8=>VqF-?HTi7RDjUn2lmkP" ++
  "K^ZC<`p\\_hMU@&]LeW$*[Aa+!f0PO1%X/\"'(cFE=Id7.JBb6,GHI$-@%oVT2A&M):>9lk;DqjmYi3NX#<" ++
  ")oW!\"4\\0K[Z5'B_9]4g8n^QCb(ShfUOTkRgdcEYNi`5#j831GL/e7RSpV;qP:nm2.J?,+*D>=a6lF-?HQ" ++
  "&@oC^(hMT'fKA%]g8W_cap)9YZ<!#V`IdULe7E[.J/MFBG-HI:mn\\02j1RScOhP4[d\\$XiNfK3*=>+A@\"" ++
  "<WE&0!;q)koT,ZO?F$*+%X\".bQL/elUpV16CaJD`=2(gRS5^]8_:Pn9kj;q'Y>#N7iB3GH5,b6D-Q4l?m" ++
  "'_o&ZWKhI([L^AB\\MTeU)Yd0%1<$*:cECGb,7@.J/a]45gR!#\"+fOPS8FHI-?@9j[Zk`6QLC<=^Xi$3]B" ++
  "NKW!p;ngfl_Db,mdcGVq2Aa+&oh\\0OP1FpMeR>*E?`QVU);:lnmq(687S'#Y45>9DTj2k%.-HXJN=3i\"/" ++
  "pZ[IWK()g^Md'L<`!#eAB]%@a./fYcEFh_59:Umn\\4&0OP1SR$\"+*>=<CG87Hc-@Ebl6Q(gXN%3',$CB?" ++
  "fo;D)GVqpbT2hiW!AFak^_:Y8#&X\"]53`6jZ9,*=>+?o;D\\10[-4JKNOLPQSMTik/UlVq2jnId.Je7RHm" ++
  "p]%\\L[W<`ZC)Bb('$,&X_A1!#9h\"@+Id.o;cFGEHf-Y3^*=$>45B'MVqUTj2iko<g8SaQ6?0&A:nhD)l`" ++
  "KeJOR/%ZIN\\1g*W!\"[XLMTPf0S]4KO_m:pVUn2@a./+;q9j7cCGb(ldYiJ,E=#Q>NeRmFHD?3-^6P78k5" ++
  "c'(^[Ih)gY\\AfL@B_:&01pMUnTKeZOF9%.$X+/SadRmJ<`*E>]54PC,?87G-H@cIbQlLdg6CWNKf!\"#<3" ++
  "'B(ojiW!;)DGb#YZ[k]_:^59Vh2\\8Me7UqponTk4jmVAFa=`$E&20l1SQR6,+OP*?>%/\"=X3i.JH-N;Dq" ++
  "g\\WZhI([]A%@K_daLfC&10OSMUe'.J^P8):9YoTkj<`!Bb64Q$\"+X3i*,ZNp;nfVqo2h\\5]_#WlcRgF?7" ++
  "Am^pGDBCbE>c)'95=&$,1;:-HG(Y8Id0<!#*`D/[L%\"KOPMVTejqU2nR7S4X3iNmk@a6+/Fl.JQ?E-=H>" ++
  "oCp_LK^<ZhA$MUe'@+cEF)9V*`f;qg:n(8>YTa]kI&[W!%\"=./dJ7#<)\\j1R2Sh0POAmBG54cb6QLg(^_" ++
  "HId\\-[ME@lpU`X3'Nf&0KioTV2eW!#]%/.J1RSPY,?CB57$XN3\"Z+4*=>8aFD9;i,bQ6k?:lmG-HDjqnO"

def codes : List (Fin 81) := witnessCode.toList.map letter

def witnessWord : List (Vertex 4 3) := codes.map parse

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem code_correct :
    let w := codes
    (∀ x : Fin 81, x ∈ w) ∧
    (∀ x y : Fin 81, parse x ≠ parse y →
      ((S 4 3).Adj (parse x) (parse y) ↔ alternates w x y = true)) := by
  native_decide

theorem parse_injective : Function.Injective parse := by
  have h : ∀ x : Fin 81, numeral (parse x) = x := by native_decide
  exact fun x y hxy => (h x).symm.trans ((congrArg numeral hxy).trans (h y))

theorem noDouble_map : (w : List (Fin 81)) → noDouble (w.map parse) = noDouble w
  | [] => rfl
  | [_] => rfl
  | x :: y :: w => by
      have IH := noDouble_map (y :: w)
      simp only [List.map_cons] at IH
      simp [noDouble, parse_injective.eq_iff, IH]

theorem witness_correct : represents (S 4 3) witnessWord := by
  refine ⟨?_, ?_⟩
  · intro u
    obtain ⟨x, rfl⟩ := parse_surjective u
    exact List.mem_map.mpr ⟨x, code_correct.1 x, rfl⟩
  · intro u v h
    obtain ⟨x, rfl⟩ := parse_surjective u
    obtain ⟨y, rfl⟩ := parse_surjective v
    have hb (z : Fin 81) :
        (decide (parse z = parse x ∨ parse z = parse y) : Bool) =
          decide (z = x ∨ z = y) := by simp [parse_injective.eq_iff]
    rw [code_correct.2 x y h]
    simp only [alternates, witnessWord, List.filter_map, Function.comp_def, hb, noDouble_map]

theorem conjecture_one_false :
    ¬ (∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ¬ wordRepresentable (S n k)) :=
  fun h => h 4 3 (by decide) (by decide) ⟨witnessWord, witness_correct⟩

#print axioms conjecture_one_false

end Petyuk
