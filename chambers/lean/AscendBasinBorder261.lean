import AscendBasinArea261

/-! Regularity at infinity and strict restoring
slope at the trace ordinate in all three sink
charts, even at a negative index. -/
open Set
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.Confinement (slope det_eq)
open Bautin (model)
variable {p : Params} {m : Plane}

namespace Area
variable (h : Area p)
include h
theorem g_pos : 0<Bautin.Sky.g p := div_pos h.pos h.bank

theorem contrast : 0<1+4*p.k*p.C := by
  have hv : 1+4*p.k*p.C=4*p.k*p.θ+p.t^2 := by
    have := h.k_pos
    have := h.bank
    unfold Params.θ Params.t
    generalize hx : 1+2*p.q=z at this ⊢
    field_simp
    rw [←hx]
    ring
  rw [hv]
  have := h.theta
  have := h.k_pos
  positivity

theorem negative_C (hq : p.q<0) : 0<p.C := by
  have hv := h.theta
  have hq' : 0<1+p.q := by linarith [h.low]
  unfold Params.θ at hv
  linarith only [hv,div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq hq') (mul_pos h.k_pos (sq_pos_of_pos h.bank))]

theorem bounds (hq : 0<p.q) : FourCycles.Confinement.Bounds p :=
  ⟨⟨hq,h.high,h.force,h.theta⟩,by linarith only [h.large],h.alpha,by
    linarith only [h.beta,mul_pos (add_pos zero_lt_one h.pos) h.theta]⟩

theorem force_end : 2*p.C*p.A+p.e<0 := by
  have he : 2*p.C*p.A+p.e=(1+p.A)*p.θ-p.α-p.β+(1+p.q)*p.t^2/p.k*(1-2*p.q-p.A) := by
    rw [p.interpolate_e h.pos h.bank.ne']
    have := h.k_pos
    have := h.bank
    unfold Params.θ Params.t
    field_simp
    unfold Params.k
    ring
  have hh : 1-2*p.q-p.A<0 := by linarith only [h.low,h.large]
  have hq : 0<1+p.q := by linarith only [h.low]
  have hb := div_pos (mul_pos hq (sq_pos_of_pos h.t_pos)) h.k_pos
  linarith only [he,h.beta,h.alpha,mul_neg_of_pos_of_neg hb hh,mul_pos (add_pos zero_lt_one h.pos) h.theta]

theorem end_slope : slope p p.A<0 := by
  have hs := h.strength
  unfold Focused.strength at hs
  have ha : 0<p.A*(1+2*p.q)-1 := by linarith only [hs,h.high]
  have he : slope p p.A=2*p.C*p.A+p.e-(p.A*(1+2*p.q)-1)*p.t^2/p.A := by
    have := h.pos
    have := h.bank
    unfold FourCycles.Confinement.slope FourCycles.Confinement.c₁ FourCycles.Confinement.c₂ Params.t
    generalize hx : 1+2*p.q=z at this ⊢
    field_simp
    rw [←hx]
    ring
  rw [he]
  exact sub_neg.mpr (h.force_end.trans (div_pos (mul_pos ha (sq_pos_of_pos h.t_pos)) h.pos))

theorem R_A : p.R p.A≤0 := by
  have he := h.alpha
  rw [Params.α,le_div_iff₀ (add_pos zero_lt_one h.pos),zero_mul] at he
  linarith only [he]

theorem R_one : 0<p.R (-1) := by
  have he := h.theta.trans h.back
  rw [Params.β,lt_div_iff₀ (add_pos zero_lt_one h.pos),zero_mul] at he
  exact he

theorem infinity : ¬badInfinity (model p) := by
  rintro ⟨⟨x,y⟩,hv,he,hyp⟩
  by_cases hy : y=0
  · subst y
    have hx : x≠0 := fun hh => hv (by simp [hh])
    have hq := h.ne
    rcases hyp with hh|hh
    · simpa [hom,model,hx,hq] using congrArg Prod.fst hh
    have hr : turn (model p) (x,0)=p.k*x^3 := by simp [turn,model,Params.k];ring
    exact mul_ne_zero (sub_pos.mpr h.right).ne' (pow_ne_zero _ hx) (hr.symm.trans hh)
  have hr : p.k*x^2-x*y-p.C*y^2=0 := by
    apply mul_left_cancel₀ hy
    simp [ang,hom,model] at he
    unfold Params.k
    linarith only [he]
  have hx : x≠0 := by
    intro hh
    simp [hh,hy,h.force] at hr
  rcases hyp with hh|hh
  · simpa [hom,model,hx,hy] using congrArg Prod.snd hh
  have hid : turn (model p) (x,y)=3*x*(p.k*x^2-x*y-p.C*y^2)-(x^2+y^2)*(2*p.k*x-y) := by
    simp [turn,model,Params.k]
    ring
  rw [hid,hr,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at hh
  have ht : 2*p.k*x-y=0 := hh.resolve_left (ne_of_gt (by positivity))
  have hd : (2*p.k*x-y)^2=(1+4*p.k*p.C)*y^2 := by linear_combination 4*p.k*hr
  rw [ht,zero_pow (by decide)] at hd
  exact (mul_pos h.contrast (sq_pos_of_ne_zero hy)).ne hd
end Area

theorem axis_zero (h : Area p) (he : p.field.eval m=0) :
    m.2≠0 ∧ m.1=p.xNull m.2 ∧ p.R m.2=0 ∧ p.field.det m= -m.2*slope p m.2 ∧
      p.field.trace m=p.h m.2 := by
  have h₀ := congrArg Prod.snd he
  rw [p.field_eval] at h₀
  change m.1*m.2+p.A/(1+2*p.q)=0 at h₀
  have hv : m.2≠0 := by
    intro hh
    rw [hh,mul_zero,zero_add] at h₀
    exact h.g_pos.ne' h₀
  have ha : m.1=p.xNull m.2 := by
    rw [p.xNull_eq,eq_div_iff hv]
    simp only [Params.t,div_eq_mul_inv] at *
    linarith
  refine ⟨hv,ha,?_⟩
  have hb : m=(p.xNull m.2,m.2) := Prod.ext ha rfl
  rw [hb,p.field_nullcline hv] at he
  exact ⟨congrArg Prod.fst he,by rw [hb,det_eq p hv],by rw [hb,p.trace_nullcline hv h.range.2.2.2]⟩


end Chambers.Ascend.Basin