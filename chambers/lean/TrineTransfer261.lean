import TrineCenter261

/-! Transfer an arbitrary finite trajectory to the field with
contracted root gaps. The common ordinate and velocity satisfy
a second-order equation whose coefficient is J. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel
variable (w : Data)

def C₂ (z : ℝ) := (1/w.P z+1/w.B₁ z)/2
def transfer (r : Data) (p : Plane) := r.place (w.pz p) (w.pu p)
def ideal (z u h a : ℝ) := h • vel w.center (w.place z u)+(a*w.H z/z,0)
def speed (r : Data) (z u h : ℝ) :=
  r.ideal z u (h*w.H z/r.H z) (h*w.H z/z*(w.U₃ z u-r.U₃ z u))

theorem cY : Continuous w.Y := continuous_snd.add continuous_const
theorem cH : Continuous w.H := by unfold H P B₁;fun_prop
theorem cpz {p : Plane} (hy : 0 < w.Y p) : ContinuousAt w.pz p := continuousAt_const.div w.cY.continuousAt hy.ne'
theorem Y_place (p : Plane) (r : Data) : r.Y (w.transfer r p)=w.Y p := by simp [transfer,r.y_at,pz]

namespace Good
variable {w r : Data} (h : w.Good) {p : Plane} {Z U : ℝ → ℝ} {x : ℝ → Plane}
  {t z u a l : ℝ}
include h

theorem cpu (hy : 0 < w.Y p) : ContinuousAt w.pu p := by
  have hh := w.cpz hy
  exact (((continuousAt_fst.add continuousAt_const).sub hh).mul hh).div
    (w.cH.continuousAt.comp hh) (h.bounds.positive (one_div_pos.mpr hy).le).ne'

theorem ctrans (hy : 0 < w.Y p) (r : Data) : ContinuousAt (w.transfer r) p := by
  have hh := w.cpz hy
  have hu := h.cpu hy
  have hs : w.pz p ≠ 0 := (one_div_pos.mpr hy).ne'
  have he := r.cH
  unfold transfer place
  fun_prop (disch := assumption)

theorem dc (hz : 0 < z) : HasDerivAt w.H (w.H z*w.C₂ z) z := by
  obtain ⟨hl,h₁,h₂,h₃⟩ := h.bounds.scale hz.le
  have hp := hl.trans (h₁.trans h₂)
  have ht := (hasDerivAt_id' z).add_const w.A
  have hu := (hasDerivAt_id' z).add_const w.B
  apply ((ht.mul hu).sqrt (mul_ne_zero hp.ne' hl.ne')).congr_deriv
  change (1*w.B₁ z+w.P z*1)/(2*w.H z)=_
  unfold C₂
  field_simp [(hl.trans h₁).ne'];rw [h₃];ring

theorem algebra (hz : 0 < z) : w.H z^2*(w.U₃ z u+(1-z*w.C₂ z)*u^2) =
    w.k*(u*w.H z)^2+w.U₂ z*(u*w.H z)+w.R z := by
  have hh := h.bounds.positive hz.le
  have he := (h.bounds.scale hz.le).2.2.2
  have hr : w.R z = w.k*(z-w.v)*(z+w.C)*w.H z^2 := by rw [he];unfold R P B₁;ring
  rw [hr,U₃,J,show w.C₁ z = w.k-1+z*w.C₂ z by unfold C₁ C₂;ring]
  field_simp;ring

theorem map_rate (hz : 0 < z) (he : Z t = z) (hu : U t = u)
    (ha : HasDerivAt Z (-l*u*w.H z) t) (hb : HasDerivAt U (l*w.H z/z*w.U₃ z u+a) t) :
    HasDerivAt (fun t => w.place (Z t) (U t)) (w.ideal z u l a) t := by
  have hZ : Z t ≠ 0 := he.trans_ne hz.ne'
  have hh := (h.dc hz).comp_of_eq t ha he.symm
  apply (((ha.sub_const w.v).add ((hb.mul hh).div ha hZ)).prodMk
    (((hasDerivAt_const t 1).div ha hZ).sub_const (1/w.v))).congr_deriv
  simp only [ideal,h.field hz,Pi.mul_apply,comp_apply,he,hu]
  ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    field_simp
    linear_combination l*(h.algebra (u:=u) hz)
  simp;field_simp

theorem rates (hy : 0 < w.Y (x t)) (hd : HasDerivAt x (l • vel w.center (x t)) t) :
    let z := w.pz (x t)
    let u := w.pu (x t)
    HasDerivAt (w.pz ∘ x) (-l*u*w.H z) t ∧ HasDerivAt (w.pu ∘ x) (l*w.H z/z*w.U₃ z u) t := by
  let z := w.pz (x t)
  let u := w.pu (x t)
  have hz : 0 < z := one_div_pos.mpr hy
  have hh := h.bounds.positive hz.le
  have hp : w.place z u=x t := h.recover hy
  have hv : HasDerivAt (fun t => (x t).2) (l*(u*w.H z/z^2)) t := by
    rw [←hp,h.field hz] at hd
    exact hd.snd
  have ha : HasDerivAt (w.pz ∘ x) (-l*u*w.H z) t := by
    apply ((hasDerivAt_const t 1).div (hv.add_const (1/w.v)) hy.ne').congr_deriv
    change (0*w.Y (x t)-1*_)/w.Y (x t)^2=_
    rw [←hp,w.y_at];field_simp;ring
  refine ⟨ha,?_⟩
  have hx : DifferentiableAt ℝ (fun t => (x t).1) t := hd.differentiableAt.fst
  have hv₂ : HasDerivAt (w.H ∘ w.pz ∘ x) _ t := (h.dc hz).comp_of_eq t ha rfl
  have hb : DifferentiableAt ℝ (w.pu ∘ x) t :=
    (((hx.add_const _).sub ha.differentiableAt).mul ha.differentiableAt).div
      hv₂.differentiableAt hh.ne'
  let a := deriv (w.pu ∘ x) t-l*w.H z/z*w.U₃ z u
  have hc := h.map_rate (Z:=w.pz ∘ x) (U:=w.pu ∘ x) (u:=u) (a:=a) hz rfl rfl ha
    (hb.hasDerivAt.congr_deriv (by unfold a;ring))
  have he : x =ᶠ[𝓝 t] (fun t => w.place ((w.pz ∘ x) t) ((w.pu ∘ x) t)) :=
    (continuousAt_const.eventually_lt (w.cY.continuousAt.comp hd.continuousAt) hy).mono
      fun _ hy => (h.recover hy).symm
  have hu := congrArg Prod.fst ((hc.congr_of_eventuallyEq he).unique hd)
  simp only [ideal,hp,Prod.fst_add] at hu
  have hu' : a*w.H z/z=0 := by linarith only [hu]
  have h₀ := (mul_eq_zero.mp ((div_eq_zero_iff.mp hu').resolve_right hz.ne')).resolve_right hh.ne'
  exact hb.hasDerivAt.congr_deriv (sub_eq_zero.mp h₀)

theorem transport (hr : r.Good) (hy : 0 < w.Y (x t)) (hd : HasDerivAt x (l • vel w.center (x t)) t) :
    HasDerivAt (w.transfer r ∘ x) (w.speed r (w.pz (x t)) (w.pu (x t)) l) t := by
  let z := w.pz (x t)
  let u := w.pu (x t)
  obtain ⟨ha,hb⟩ := h.rates hy hd
  have hz : 0 < z := one_div_pos.mpr hy
  have hh : r.H z ≠ 0 := (hr.bounds.positive hz.le).ne'
  refine hr.map_rate (Z:=w.pz ∘ x) (U:=w.pu ∘ x) (z:=z) (u:=u) (l:=l*w.H z/r.H z)
    (a:=l*w.H z/z*(w.U₃ z u-r.U₃ z u)) hz rfl rfl (ha.congr_deriv ?_) (hb.congr_deriv ?_)
  · change -l*u*w.H z=_
    field_simp
  change l*w.H z/z*w.U₃ z u=_
  field_simp;ring

end Good
end Chambers.Trine.Data