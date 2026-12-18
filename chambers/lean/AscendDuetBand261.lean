import AscendDuetCap261

/-! On the height interval required by simultaneous
    occupation, a mixed saddle graph forces positive trace
    at every mark of its side. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {b : FourCycles.Positive.Profile}

structure Band (p : Params) : Prop extends LargerSide p where
  low : 0<res p (angle p 0) 0
  high : res p (north p) 0≤0

theorem band (w : LargerSide p) (h : FourCycles.Positive.Represents p b)
    (hu : B p*b.ρ*b.S≤p.A*J p) : Band p := by
  obtain ⟨hb,_,_,_,hi⟩ := bounds w
  refine ⟨w,?_,?_⟩
  · rw [(horizontal w h 0).1,mul_zero,sub_zero]
    exact mul_pos hi (mul_pos (mul_pos (by linarith) b.ρ_pos) b.S_pos)
  rw [←eq_one w,(horizontal w h 1).1,mul_one]
  exact mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr hu)

def extra (u : Flight p) (y : ℝ) := gain p (u.tangent y)+u.ratioTerm y

variable (h : Band p) (u : Flight p) {y : ℝ}
include h
theorem Band.mirror : Band p.flipped := by
  have he : angle p.flipped 0=angle p 0 := rfl
  refine ⟨h.toLargerSide.mirror,?_,?_⟩
  · rw [he,(dual_rail h.toLargerSide _).1]
    exact div_pos h.low (sq_pos_of_pos h.pos)
  rw [Press.north_flip,(dual_rail h.toLargerSide _).1]
  exact div_nonpos_of_nonpos_of_nonneg h.high (sq_nonneg _)

theorem Band.start : angle p 0<u.firstValue ∧ u.firstValue≤slope u.b := by
  have hl := h.low
  have hr := h.high
  rw [first_sign u] at hl
  rw [Press.north_eq u,first_sign u] at hr
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hl (first_weight u).le),
    sub_nonpos.mp (nonpos_of_mul_nonpos_right hr (first_weight u))⟩

theorem Band.extra (hy : 0<y) : 0<Duets.extra u y := by
  obtain ⟨hl,hr⟩ := h.start u
  have hk : 0<p.k := sub_pos.mpr h.right
  have he : p.k*angle p 0=p.q/(1+2*p.q) := by
    unfold angle;have := h.left;field_simp;ring
  unfold Duets.extra gain
  rw [←he]
  exact add_pos_of_pos_of_nonneg
    (sub_pos.mpr (mul_lt_mul_of_pos_left (hl.trans_le (u.tangent_over hr hy)) hk)) (u.ratio_nonneg hr hy)

theorem Band.identity (z : Plane) (hy : 0<z.2) :
    ((2*u.tangent z.2+u.ratioTerm z.2)*z.2+off p-z.1)*(p.field.eval z).2-z.2*(p.field.eval z).1=
    (share p*p.field.trace z-Duets.extra u z.2*z.2)*u.span z := by
  rw [evalu,u.cofactor z hy,trace]
  have hq := h.left
  congr 1
  simp [tr,model,off,share,gain,Duets.extra,Flight.term]
  field_simp;ring

omit h in
theorem span_pos (hy : 0<m.2) (he : p.field.eval m=0) : 0<u.span m := by
  rw [u.span_run,←evalu,he,Prod.snd_zero,sub_zero]
  exact u.run_pos hy

include u in
theorem Band.hot (hy : 0<m.2) (he : p.field.eval m=0) : 0<p.field.trace m := by
  have hv := h.identity u m hy
  rw [he] at hv
  simp only [Prod.snd_zero,Prod.fst_zero,mul_zero,sub_self] at hv
  have hc := (mul_eq_zero.mp hv.symm).resolve_right (span_pos u hy he).ne'
  have hq := h.left
  exact pos_of_mul_pos_right ((sub_eq_zero.mp hc).symm ▸ mul_pos (h.extra u hy) hy) (by unfold share;positivity)

theorem Band.span_deriv (L : FourCycles.Loop p.field) (t : ℝ) (hy : 0<(L.z t).2) :
    HasDerivAt (fun t => u.span (L.z t))
      ((share p*p.field.trace (L.z t)-Duets.extra u (L.z t).2*(L.z t).2)*u.span (L.z t)) t := by
  rw [←h.identity u _ hy]
  have hv : HasDerivAt (fun t => (L.z t).2) (p.field.eval (L.z t)).2 t := (L.ode t).snd
  have hx : HasDerivAt (fun t => (L.z t).1) (p.field.eval (L.z t)).1 t := (L.ode t).fst
  have ht := (u.tangent_rate hy).comp t hv
  apply (((ht.mul (hv.pow 2)).add (((hasDerivAt_const t (off p)).sub hx).mul hv)).sub_const (dip p)).congr_deriv
  simp;field_simp;ring

end Chambers.Ascend.Duets
