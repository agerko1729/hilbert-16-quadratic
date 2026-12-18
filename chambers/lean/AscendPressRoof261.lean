import AscendPressBend261
import AscendRoofBound261

/-! At trace zero the corrected opposite graph has
no first-order error. Both directions are admissible. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open Ascend (Base LargerSide)
variable {p : Params} (u : Flight p.flipped)

theorem all_bound :
    ∃ C, 0<C ∧ ∀ y, 0<y →
      |(1+y)*shape p (u.tangent y) y|≤C ∧
      |(1+y)*tilt p (u.tangent y) (u.ratioTerm y) y|≤C := by
  obtain ⟨D,hD⟩ := u.res_growth
  let S := u.swept ×ˢ Icc (-D) D
  let f := fun z : W => max |size p z| |rise p z|
  have hc : ContinuousOn f S := by
    intro z hz
    have hr := u.rate_pos hz.1
    have hh : ContinuousAt f z := (size_reg hr).abs.max (rise_reg hr).abs
    exact hh.continuousWithinAt
  obtain ⟨B,hB⟩ := ((u.swept_compact.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun y hy => ?_⟩
  have hv : shade u y∈S := ⟨u.sheet_mem hy,abs_le.mp (hD y hy)⟩
  have h := (hB (mem_image_of_mem f hv)).trans (le_max_right (1:ℝ) B)
  unfold f at h
  rw [size_eq u hy,rise_eq u hy,max_le_iff] at h
  exact h

include u in
theorem roof_flat (hp : LargerSide p) (ht : p.R p.A=0) :
    ∃ M, 0<M ∧ ∀ c, ∀ t : Params, LargerSide t → t.q=p.q → t.C=p.C →
      t.A=p.flipped.A+c*(V p).1 → t.e≤p.flipped.e+c*(V p).2.1 →
      t.j+c^2*M<p.flipped.j+c*(V p).2.2 → Nonempty (Roof t) := by
  let f := fun y => shape p (u.tangent y) y
  let g := fun y => tilt p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,_,hB⟩ := all_bound u
  obtain ⟨M,hM,hr⟩ := upper_rem p.flipped (V p) B
  refine ⟨M,hM,?_⟩
  intro c t hw hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  refine ⟨⟨hw,p.flipped,hq,hC,u,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((move_D u hp hy).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  apply sub_neg.mp
  let m := u.tangent y
  let n := u.ratioTerm y
  have hx := outruns (t:=shift p.flipped (V p) c) (r:=t)
    (m:=m+c*f y) (n:=n+c*g y) hq.symm hC.symm hA.symm he hj hy
  suffices he : res (shift p.flipped (V p) c) (m+c*f y) y-
      (n+c*g y)*Flight.run (shift p.flipped (V p) c) (m+c*f y) y≤c^2*M by
    unfold edited
    exact lt_of_add_lt_add_right (by simpa only [zero_add] using (hx.trans_le he))
  rw [expand]
  have hQ := (u.run_pos hy).ne'
  have hz : n*Flight.run p.flipped m y=res p.flipped m y := div_mul_cancel₀ _ hQ
  have hg : g y*Flight.run p.flipped m y=RV p.flipped (V p) m y-square p y+
      f y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped (V p) y := div_mul_cancel₀ _ hQ
  have he : square p y=0 := by simp [square,FourCycles.Variation.κ,ht]
  rw [hz,hg,he]
  have hh := hr (f y) (g y) y hy (hB y hy).1 (hB y hy).2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c)]

end Chambers.Bautin.Sky.Pull