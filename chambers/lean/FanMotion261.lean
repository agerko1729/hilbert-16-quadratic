import Fan261

/-! Local radial derivatives near an affine saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face.Fan
variable {f g : Coeff} {K : Set Plane} {p : Plane} {r x : ℝ}
  {B : Face} (w : B.Fan K)

def cut (r : ℝ) := B.point r (w.R r)
def S (f : Coeff) (r : ℝ) := B.tangent f r (w.R r)

theorem ccut : Continuous w.cut := w.cont.smul B.cont_dir

theorem starts (hp : B.e ∈ rim K) : w.R 0 = 1 :=
  B.unique_cut (w.pos 0) zero_lt_one w.near.self_of_nhds (by rwa [B.mid])

theorem sparse (hs : (zeros f).Finite) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → vel f (w.cut r) ≠ 0 := by
  let H := w.cut ⁻¹' zeros f
  have hi : Injective w.cut := LeftInverse.injective (show LeftInverse B.u w.cut from
    fun r => B.u_point (w.pos _).ne' _)
  have hS : (H \ {0}).Finite := (hs.preimage hi.injOn).subset sdiff_subset
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds (x:=0) (by simp)] with r hr hn he
  exact hr ⟨he,hn⟩

theorem below (hx : 0 < B.X p) (hp : p ∈ K) (hr : w.cut (B.u p) ∈ rim K) :
    w.R (B.u p) ≤ B.X p := by
  have hm : (w.R (B.u p)/B.X p) • p ∈ rim K := by
    unfold cut at hr
    rw [B.ratio_eq hx.ne',←B.coords hx.ne'] at hr
    exact hr
  exact (div_le_one hx).mp (rim_le hp hm)

theorem outside (hx : 0 < B.X p) (hp : p ∈ inner K) (hr : w.cut (B.u p) ∈ rim K) :
    B.X p < w.R (B.u p) := by
  rw [B.coords hx.ne',B.ratio_eq (w.pos (B.u p)).ne'] at hp
  exact (div_lt_one (w.pos _)).mp (inner_lt hr.1 hp)

theorem slope_cont (h : Sweep f K) (hr : 0 < spin f (w.cut r)) : ContinuousAt (w.S f) r := by
  have hn : B.angular f (w.R r) r ≠ 0 := (B.positive h.toRotor _ _ hr).ne'
  have hc := w.cont
  unfold S tangent growth angular Polar.A Polar.P Polar.rate Polar.K Polar.H Polar.A Polar.P Polar.B Polar.Q
  fun_prop (disch := exact hn)

theorem touches (h : Sweep f K) (hr : 0 < spin f (w.cut r))
    (hm : ∀ᶠ t in 𝓝 r, w.cut t ∈ rim K) : contact w.R (w.S f) r := by
  obtain ⟨z,hz,hw,h₀,hk⟩ := h.through _ hm.self_of_nhds.1 (spin_move hr)
  let u := B.u ∘ affine ∘ z
  let x := B.X ∘ affine ∘ z
  have hx : x 0 = w.R r := by simp [x,h₀,cut,x_point]
  have hu : u 0 = r := by simp [u,h₀,cut,u_point _ (w.pos r).ne']
  have hp : 0 < x 0 := hx.symm ▸ w.pos r
  have hv : 0 < B.angular f (w.R r) r := B.positive h.toRotor _ _ hr
  obtain ⟨hx',hu'⟩ := B.rates h.toRotor hz hw hp
  change HasDerivAt x ((z 0).2*(x 0*B.growth f (x 0) (u 0))) 0 at hx'
  change HasDerivAt u ((z 0).2*B.angular f (x 0) (u 0)) 0 at hu'
  rw [hx,hu] at hx' hu'
  refine ⟨u,x,_,mul_pos hw hv,hu,hx,hu',hx'.congr_deriv ?_,?_⟩
  · unfold S tangent; field_simp
  · rw [←hu] at hm
    filter_upwards [continuousAt_const.eventually_lt hx'.continuousAt hp,hu'.continuousAt.eventually hm]
      with t ht he
    exact w.below ht (hk t) he

theorem moving (h : Sweep f K) (hfin : (zeros f).Finite) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → w.cut r ∈ rim K ∧ B.Piece f K w.R r := by
  have hm : ∀ᶠ r in 𝓝 (0:ℝ), w.cut r ∈ rim K := w.near
  filter_upwards [eventually_eventually_nhds.mpr hm, w.sparse hfin] with r hr hv hn
  have hp := hr.self_of_nhds
  have hs := h.moving hp.1 (hv hn)
  refine ⟨hp,w.pos _,hp.1,B.positive h.toRotor _ _ hs,?_⟩
  apply contact.derivative w.cont (w.slope_cont h hs)
  filter_upwards [continuousAt_const.eventually_lt ((spin_cont f).comp w.ccut).continuousAt hs,
    eventually_eventually_nhds.mpr hr] with t ht ht'
  exact w.touches h ht ht'

end Chambers.Wheel.Face.Fan