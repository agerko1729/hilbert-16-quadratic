import AscendRoofHit261

/-! A lower comparison graph above the source
forces a positive-radius fixed return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Well
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Roof)
variable {p : Params} {m : Plane} (h : Well p m)
variable (ht : 0<p.field.trace m) (u : Roof p)
    (hf : (Limit.fixed (model p)).Finite) (hw : 0<u.span m)

def energy (p : Params) (m : Plane) (x : ℝ) := Collar.energy (model p) m (launch m x-m)
theorem energy_eq (x : ℝ) : energy p m x=x^2*energy p m 1 := by
  simp [energy,launch,Collar.energy,Collar.metric,Collar.dot,Affine.act]
  ring

include h in
theorem energy_one : 0<energy p m 1 := by
  have hd : 0<det (model p) m := (determinant _ _).symm.trans_gt h.positive
  have hs : 0<Affine.sq (launch m 1-m) := by simp [Affine.sq,launch]
  exact (mul_pos hd hs).trans_le (Collar.lower (model p) m _)

include h ht hf hw in
theorem roof_cycle : ∃ x, FourCycles.One.Stable.Cross p m x := by
  have hb : 0<h.roof u := by
    apply (h.roof_at u 0).mp
    rw [show launch m 0=m by simp [launch]]
    exact ⟨h.upper,hw⟩
  have hs := h.spring ht
  have hg := Collar.radius_pos hs.2.1 hs.2.2.ne'
  have hc : Continuous (energy p m) := by
    have he : energy p m=fun x => x^2*energy p m 1 := funext energy_eq
    rw [he];fun_prop
  have ho : energy p m 0<Collar.radius (model p) m := by rw [energy_eq];simpa using hg
  obtain ⟨L,hL,hv⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 (h.roof u) from Ioo_mem_nhdsGT hb).and
    ((hc.continuousAt.eventually_mem (Iio_mem_nhds ho)).filter_mono nhdsWithin_le_nhds)).exists
  let R := h.roof u
  have hr (x : ℝ) (hx : x∈Icc L R) := h.roof_hit ht u hf ⟨hL.1.trans_le hx.1,hx.2⟩
  obtain ⟨z,t,hz,hw,ht',h₀,hy,hR,_⟩ := hr L ⟨le_rfl,hL.2.le⟩
  obtain ⟨d,_,hd,he⟩ := Spring.energy_floor hs hz hw
  have hmin := he t ht'.le
  rw [hd,h₀,hy] at hmin
  change min _ (energy p m L)≤energy p m (rayReturn p.field m L) at hmin
  rw [min_eq_right hv.le,energy_eq L,energy_eq (rayReturn p.field m L)] at hmin
  have hle := (mul_le_mul_iff_left₀ h.energy_one).mp hmin
  have hl : 0≤Confinement.delta p.field m L := sub_nonneg.mpr (by nlinarith only [hle,hL.1,hR.pos'])
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := hr R ⟨hL.2.le,le_rfl⟩
  have hf' (x : ℝ) (hx : x∈Icc L R) : HasRay p.field m x := by
    obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := hr x hx;exact hh
  have hD : ContinuousOn (Confinement.delta p.field m) (Icc L R) := fun x hx =>
    ((((hf' x hx).regular h.zero).1.sub analyticAt_id).continuousAt).continuousWithinAt
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hL.2.le hD ⟨sub_nonpos.mpr he.le,hl⟩
  exact ⟨x,h.zero,h.upper,hf' x hx,sub_eq_zero.mp hz⟩

end Chambers.Ascend.Well