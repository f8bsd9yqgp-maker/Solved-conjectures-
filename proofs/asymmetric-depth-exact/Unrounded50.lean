import SparseDepth
open Finset
namespace Unrounded50
open SparseDepth
abbrev V := Fin 50
def rows : Array Nat := #[4194302,17175675901,17575018761467,1108428097336631,265945331386895,314622612492303,851959679730439,865606171929607,682834510581835,488745983289427,216289758224525,751058048189077,327049220022569,1057910992426633,232587248676977,941663699534289,572500636900625,176395505158241,604255385998497,354680778762785,166321107588929,136652194721665,221729943904646,10291739636230,990422489825338,756694063154762,253244716226954,676364479669042,636006334298194,169437761488018,502574392429922,338238664934818,664680922438306,317679068198594,652333769493548,627297721999692,398574953995340,191601079202868,375097037852884,392643784558164,1021191973525908,620368231950564,786017891387236,444449136155428,398356642841272,21691969706776,22906610967832,858857753701912,732080414175976,429965334391240]
def adj (u v : V) : Prop := Nat.testBit rows[u.val]! v.val = true
instance (u v : V) : Decidable (adj u v) := by unfold adj; infer_instance
def G : Graph V where
  Adj := adj
  symm := by
    intro u v
    have h : ∀ u v, adj u v → adj v u := by native_decide
    exact h u v
  loopless := by native_decide
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adj a b))
theorem degrees : ∀ v : V, degree G v = 21 := by native_decide
theorem common_neighbours : ∀ u v : V, u ≠ v →
    ((nbr G u) ∩ (nbr G v)).card = if G.Adj u v then 8 else 9 := by native_decide
theorem edges : edgeCount G = 525 := by native_decide
theorem bound_value : publishedBound 50 (21/2) 0 = 24 := by norm_num [publishedBound]
theorem depth_at_most_24 : Admits G 25 :=
  swapWitness G (u := 0) (v := 1) (by decide) 25 (by native_decide)
#print axioms common_neighbours
#print axioms bound_value
#print axioms depth_at_most_24
end Unrounded50
