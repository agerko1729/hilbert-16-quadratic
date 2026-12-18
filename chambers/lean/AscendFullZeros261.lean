import AscendCurved261
import AscendReach261

/-! Simplicity of the two ends and exclusion of every competing
finite equilibrium in a closed profile, including zero marked trace. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Confinement (slope det_eq)
open Bautin (model)
variable {p : Params} {b : FourCycles.Positive.Profile} {m x : Plane}

namespace LargerSide
variable (h : LargerSide p)
include h
theorem g_pos : 0<Bautin.Sky.g p := div_pos h.pos (by linarith only [h.left])
theorem upper (hf : Bautin.Sky.Pure (model p)) : Bautin.Sky.Upper p :=
  ⟨h.left,h.right,h.g_pos,h.down,fun _ hv _ => hf.boundary hv⟩
theorem infinity : ¬badInfinity (model p) := by
  rintro ⟨⟨x,y⟩,hv,he,hyp⟩
  by_cases hy : y=0
  · subst y
    have hx : x≠0 := fun hh => hv (by simp [hh])
    have hq := h.left.ne'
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
    simp [hh,hy,h.down.ne] at hr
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
end LargerSide

theorem axis_zero (h : LargerSide p) (he : p.field.eval m=0) :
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
  exact ⟨congrArg Prod.fst he,by rw [hb,det_eq p hv],by rw [hb,p.trace_nullcline hv h.hp.2.2.2]⟩

namespace FullBox
variable (h : FullBox p b) (w : LargerSide p)
include h w

theorem lower_zero (he : p.field.eval m=0) (hy : m.2<0) :
    m.2< -1 ∧ 0<p.field.det m ∧ p.field.trace m<0 := by
  obtain ⟨_,_,hv,hd,ht⟩ := axis_zero w he
  have hr : m.2< -1 := lt_of_not_ge (fun ha => (h.opposite ⟨ha,hy⟩).ne' hv)
  refine ⟨hr,?_,?_⟩
  · rw [hd]
    exact mul_pos (neg_pos.mpr hy) (h.negative w hr hv)
  rw [ht,Params.h]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans w.pos)) (by linarith)) hy

theorem cap_zero (hh : Soft p) (he : p.field.eval m=0) (hy : p.A≤m.2) :
    slope p m.2<0 ∧ 0<p.field.det m := by
  obtain ⟨_,_,hv,hd,_⟩ := axis_zero w he
  have hs := h.positive w hy hv hh
  exact ⟨hs,hd.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos (w.pos.trans_le hy)) hs⟩

theorem unique_zero (hh : Soft p) (he : p.field.eval m=0) (hy : p.A≤m.2)
    (hf : p.field.eval x=0) (hx : p.A≤x.2) : x=m := by
  obtain ⟨_,h₁,h₂,_⟩ := axis_zero w he
  obtain ⟨_,h₃,h₄,_⟩ := axis_zero w hf
  have hs := h.unique w hx h₄ hy h₂ hh
  exact Prod.ext (by rw [h₃,hs,h₁]) hs

theorem split_zero (hh : Short p) (he : p.field.eval m=0) (hy : p.A≤m.2)
    (hf : p.field.eval x=0) : x.2<0 ∨ x=m := by
  rcases lt_or_gt_of_ne (axis_zero w hf).1 with hx|hx
  · exact .inl hx
  apply Or.inr
  apply h.unique_zero w hh.soft he hy hf
  exact le_of_not_gt (fun e => (hh x.2 ⟨hx,e⟩).ne' (axis_zero w hf).2.2.1)

theorem pure (hh : Short p) : Bautin.Sky.Pure (model p) := by
  intro x he
  rw [←evalu] at he
  rw [←determinant]
  rcases lt_or_gt_of_ne (axis_zero w he).1 with hx|hx
  · exact (h.lower_zero w he hx).2.1
  exact (h.cap_zero w hh.soft he (le_of_not_gt (fun e => (hh x.2 ⟨hx,e⟩).ne' (axis_zero w he).2.2.1))).2

theorem finite (hh : Short p) (he : p.field.eval m=0) (hy : p.A≤m.2) (ht : p.field.trace m≠0) :
    ¬badFinite (model p) := by
  rintro ⟨x,hx,hd|⟨_,hd⟩⟩
  · exact (h.pure w hh x hx).ne' hd
  rw [←trace] at hd
  rw [←evalu] at hx
  rcases h.split_zero w hh he hy hx with hv|rfl
  · exact (h.lower_zero w hx hv).2.2.ne hd
  exact ht hd

end FullBox
end Chambers.Ascend
