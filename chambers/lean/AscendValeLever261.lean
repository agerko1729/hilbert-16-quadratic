import AscendValeColumns261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

open FourCycles Joint
variable {i : ℝ}
def lever (p : Params) (a : Patch→Plane) (r : ℝ) (d : Base) := col (gapD p (fixed a p)) (0,d) (r,base p)

theorem lever_cont (p : Params) (a : Patch→Plane) (r : ℝ) : Continuous (lever p a r) :=
  (fderiv ℝ (gapD p (fixed a p)) (r,base p)).continuous.comp (continuous_const.prodMk continuous_id)

theorem lever_up (h : Area p) (ha : Pin p m a) (hc : Cross p m c) (hd : deriv (δ p m) c=0)
    (hi : 0 < i) : 0<lever p a c (raise i) := by
  have he : fixed a p (base p)=m := ha.point
  have hv : Cross p (fixed a p (base p)) c := he.symm ▸ hc
  have hs := fixed_reg ha
  have hD := (regular_ray (fit_reg p).contDiffAt.analyticAt hs hv.ray hv.zero).1
  have hr : col (gapD p (fixed a p)) rad (c,base p)=0 := by
    rw [←radial (D:=gapD p (fixed a p)) hD.differentiableAt]
    change deriv (δ p (fixed a p (base p))) c=0
    rwa [he]
  have h₀ : gapD p (fixed a p) (loc p c)=0 := sub_eq_zero.mpr hv.fix
  obtain ⟨w⟩ := raw hs hv.pos hv.zero hv.ray h₀
  obtain ⟨q,hq⟩ := w.regular h.range
  have hh := area_shear hq h rfl h₀ hr
  have hb := area_bias hq h rfl h₀ hr
  unfold lever
  rw [show ((0:ℝ),raise i)=shear+i • bias by ext <;> simp [raise,shear,bias]]
  simp only [col,map_add,map_smul,smul_eq_mul] at *
  exact add_pos hh (mul_pos hi hb)

theorem echo_gain (h : Area p) (ha : Pin p m a) (hc : Cross p m c)
    (hd : 0<lever p a c d) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),0<z.2 →
      echo a z.1<echo a (z.1.1,straight d (z.1.2,z.2)) := by
  let H := fun z : (ℝ × Patch) × ℝ => (z.1.1,straight d (z.1.2,z.2))
  let G := echo a ∘ H
  have hp : AnalyticAt ℝ H ((c,code p),0) := by apply ContDiffAt.analyticAt;unfold H straight;fun_prop
  have h₀ : H ((c,code p),0)=(c,code p) := by simp [H]
  have hh : AnalyticAt ℝ G ((c,code p),0) := (echoes h.toIndex ha hc.zero hc.ray).1.comp_of_eq hp h₀
  have he : fixed a p (base p)=m := ha.point
  have hv : Cross p (fixed a p (base p)) c := he.symm ▸ hc
  have hD : DifferentiableAt ℝ (gapD p (fixed a p)) (c,base p) :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt (fixed_reg ha) hv.ray hv.zero).1.differentiableAt
  have hw := (hasDerivAt_const (0:ℝ) c).prodMk (Duets.OneEach.L_rate d (base p) 0)
  have hu : HasDerivAt (fun t => G ((c,code p),t)) (lever p a c d) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp)
  have hl : signed true (deriv (fun t => G ((c,code p),t)) 0) := by rw [hu.deriv];exact hd
  filter_upwards [signed_step hh hl] with z hz hs
  simpa only [G,Function.comp_apply,H,straight_start] using sub_pos.mp (hz hs)

theorem Seat.stays (h : Seat p b d) : ∀ᶠ w in 𝓝 d,Seat p b w := by
  rcases h with hs|⟨v,hv,he⟩
  · exact Eventually.of_forall fun _=>.inl hs
  have hc : Continuous (speed p v) := by unfold speed;fun_prop
  cases b
  · exact (hc.continuousAt.eventually_mem (Iio_mem_nhds he)).mono fun _ hr=>.inr ⟨v,hv,hr⟩
  exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds he)).mono fun _ hr=>.inr ⟨v,hv,hr⟩

end Chambers.Ascend.Basin.Vale
