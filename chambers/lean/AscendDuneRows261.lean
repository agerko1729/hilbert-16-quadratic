import AscendDuneBridge261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}

def side (b : Bool) (r : ℝ) := if b then r<0 else 0<r
structure Backing (n : ℕ) (b : Bool) (c : Params) (m z : Plane) : Prop extends Glass n c m z where
  signed : side b (c.field.trace m)
  back : c.field.trace z<0
def attached (n : ℕ) (b : Bool) : Set Last.Row :=
  {x | ∃c m z,Backing n b c m z ∧ Visit x.val (model c)}

theorem reachable (hn:n≠0) : Last.sector n 2 0 ⊆ attached n true ∪ attached n false := by
  intro x h
  obtain ⟨u,m,hu,hj,ha,hb⟩ := interior h hn
  have hr := hu.low.1.reg
  have hw := hu.low.1.warm
  obtain ⟨z,hsp,hpv|hpo⟩ := passive h hu hj ha.ne' hb.ne'
  · obtain ⟨c,v,r,hc,hm,s,hs,he,hf⟩ := hsp.dual.glass hb (dual_live hr) ((dual_sizes u m).trans hu.low.1.size)
    rw [dual_trace] at he hf
    exact Or.inl ⟨c,v,r,⟨hc,he.trans_lt (mul_neg_of_pos_of_neg hs (neg_neg_of_pos hw)),
      hf.trans_lt (mul_neg_of_pos_of_neg hs (neg_neg_of_pos hpv.2))⟩,
      ((Access.from_join hj).trans (dual_access hr)).trans hm⟩
  obtain ⟨c,v,r,hc,hm,s,hs,he,hf⟩ := hsp.glass ha hr hu.low.1.size
  exact Or.inr ⟨c,v,r,⟨hc,(mul_pos hs hw).trans_eq he.symm,hf.trans_lt (mul_neg_of_pos_of_neg hs hpo.2)⟩,(Access.from_join hj).trans hm⟩

def linked (n : ℕ) (b : Bool) : Prop := ∀ ⦃c d : Params⦄ ⦃m z r t : Plane⦄,
  Backing n b c m z → Backing n b d r t → Visit (model c) (model d)

theorem row_le_one (h : linked n b) : (ConnectedComponents.mk '' attached n b).encard ≤ 1 := by
  apply encard_le_one_iff_subsingleton.mpr
  rintro _ ⟨x,⟨c,m,z,hm,hx⟩,rfl⟩ _ ⟨y,⟨d,r,t,hr,hy⟩,rfl⟩
  exact ((hx.trans (h hm hr)).trans hy.symm).equal

theorem signed_short (hn : n≠0) (h : linked n true) (k : linked n false) : Last.tally n 2 0 ≤ 2 := by
  unfold Last.tally
  apply le_trans (encard_mono (image_mono (reachable hn)))
  rw [image_union]
  exact (encard_union_le _ _).trans ((add_le_add (row_le_one h) (row_le_one k)).trans (by norm_num))

end Chambers.Ascend.Dune
