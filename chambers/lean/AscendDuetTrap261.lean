import AscendDuetCanopyHit261
import AscendDuetStem261

/-! A constant inward barrier closes the entire horizontal
    return interval and forces a negative exterior sign. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky
variable {p : Params} {m : Plane} {s x : ℝ} (w : LargerSide p)

def inward (p : Params) (s : ℝ) := ∀y,0<y → res p s y<0

def canopy (hs : 2*p.k*s<1) (hf : inward p s) : Canopy p where
  region := w
  s := s
  small := hs
  tangent := fun _ => s
  ratioTerm := fun _ => 0
  tangent_rate := fun {y} _ => by simpa using hasDerivAt_const y s
  tangent_bound := ⟨|s|+1,by positivity,fun _ _ => le_add_of_nonneg_right zero_le_one⟩
  ratio_bound := ⟨1,zero_lt_one,fun _ _ => by simp⟩
  end_high := tendsto_const_nhds
  ratioTerm_high := tendsto_const_nhds
  strict := fun y hy => by simpa using hf y hy

include w in
theorem periodic_inside_board (L : Loop p.field) (hf : inward p s) (hy : ∀ t,0<(L.z t).2)
    {a : ℝ} (ha : 0<board p s (L.z a)) (t : ℝ) : 0<board p s (L.z t) := by
  by_contra! ht
  let Y t := board p s (L.z t)
  let X t := share p*p.field.trace (L.z t)-gain p s*(L.z t).2
  let G t := -(L.z t).2*res p s (L.z t).2
  have hc : Continuous X := by
    have := L.continuous
    unfold X FourCycles.Field.trace FourCycles.Poly.dx FourCycles.Poly.dy
    fun_prop
  have hcont : Continuous Y := continuous_iff_continuousAt.mpr fun t => (board_deriv w s L t).continuousAt
  obtain ⟨v,hv⟩ := intermediate_value_univ t a hcont (show 0∈Icc (Y t) (Y a) from ⟨ht,ha.le⟩)
  let W := fun x => Real.exp (-(∫ u in v..x, X u))
  let Z := fun x => W x * Y x
  have hW (x : ℝ) : HasDerivAt W (W x * (-X x)) x :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable v x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg.exp
  have hZ (x : ℝ) : HasDerivAt Z (W x * G x) x := by
    apply ((hW x).mul (board_deriv w s L x)).congr_deriv
    unfold X G;ring
  have hd : Differentiable ℝ Z := fun x => (hZ x).differentiableAt
  have hz : Z v = Z (v + L.T) := by simp [Z,show Y (v+L.T)=Y v from congrArg (board p s) (L.per v),hv]
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right v L.pos)
    hd.continuous.continuousOn hz (fun u _ => hZ u)
  exact (mul_pos (Real.exp_pos _) (mul_pos_of_neg_of_neg (neg_neg_of_pos (hy x)) (hf _ (hy x)))).ne' hx

include w in
theorem cross_inside (hs : inward p s) (h : Cross p m x) (hb : 0<board p s m) :
    0<board p s (launch m x) := by
  have hg := upper_orbit h.periodic h.surrounds h.zero h.pos
  obtain ⟨a,h₀,_,h₁⟩ := launches h.periodic h.surrounds
  obtain ⟨z,hz,hu,⟨T,hT,hp⟩,he⟩ := h.periodic
  let L : Loop p.field := ⟨z,hz,hu,T,hT,hp⟩
  obtain ⟨t,ht⟩ : launch m (a false)∈range L.z := he ▸ h₁ false
  obtain ⟨y,hy⟩ : launch m x∈range L.z := he ▸ h.launch_mem
  have hv : 0<board p s (L.z t) := by
    rw [ht,show board p s (launch m (a false))=board p s m-a false*m.2 by simp [board,launch];ring]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h₀ h.pos).trans hb)
  rw [←hy]
  exact periodic_inside_board w L hs (fun t => hg (he.symm ▸ mem_range_self t)) hv y

theorem trapped_source (h : Well p m) (ht : 0<p.field.trace m) (hz : Pure (model p))
    (hs : 2*p.k*s<1) (hf : inward p s) (hm : 0<board p s m) :
    ∃R,0<R ∧ Stem p m R ∧ Free p m R ∧ D p m R<0 := by
  let u := canopy h.region hs hf
  let R := h.canopy u
  have hp : 0<R := (h.canopy_at u 0).mp (by
    rw [show launch m 0=m by simp [launch]]
    exact ⟨h.upper,hm⟩)
  have hv (x : ℝ) (hx : x∈Ioc 0 R) := h.canopy_hit ht u (h.region.finite_fixed hz) hx
  have hh (x : ℝ) (hx : x∈Ioc 0 R) : FourCycles.Confinement.HasRay p.field m x ∧
      rayReturn p.field m x<R := by
    obtain ⟨_,_,_,_,_,_,_,hh,hu⟩ := hv x hx
    exact ⟨hh,hu⟩
  refine ⟨R,hp,fun x hx => (hh x hx).1,fun x hx => (h.canopy_at u x).mp ?_,sub_neg.mpr (hh _ ⟨hp,le_rfl⟩).2⟩
  exact ⟨by simpa [launch] using h.upper,cross_inside h.region hf hx hm⟩

end Chambers.Ascend.Duets
