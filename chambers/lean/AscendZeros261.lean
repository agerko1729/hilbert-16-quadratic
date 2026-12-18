import AscendCircuit261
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

theorem zero_form (h : OneSide p) (he : p.field.eval m=0) :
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

def Short (p : Params) := ∀ y∈Ioo 0 p.A, 0<p.R y
def Soft (p : Params) := ∀ y∈Ioo 0 p.A, 0≤p.R y
theorem Short.soft (h : Short p) : Soft p := fun y hy => (h y hy).le

namespace Box
variable (h : Box p b) (w : OneSide p)
include h w

theorem lower_zero (he : p.field.eval m=0) (hy : m.2<0) :
    m.2< -1 ∧ 0<p.field.det m ∧ p.field.trace m<0 := by
  obtain ⟨_,_,hv,hd,ht⟩ := zero_form w he
  have hr : m.2< -1 := lt_of_not_ge (fun ha => (h.opposite ⟨ha,hy⟩).ne' hv)
  refine ⟨hr,?_,?_⟩
  · rw [hd]
    exact mul_pos (neg_pos.mpr hy) (w.negative hr hv (h.opposite ⟨le_rfl,by norm_num⟩).le)
  rw [ht,Params.h]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans w.pos)) (by linarith)) hy

theorem cap_zero (hh : Soft p) (he : p.field.eval m=0) (hy : p.A≤m.2) :
    slope p m.2<0 ∧ 0<p.field.det m := by
  obtain ⟨_,_,hv,hd,_⟩ := zero_form w he
  have hs : slope p m.2 < 0 := by
    rcases hy.eq_or_lt with e|e
    · rw [←e] at hv ⊢
      exact w.weak hv hh
    exact w.positive e hv h.weak
  exact ⟨hs,hd.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos (w.pos.trans_le hy)) hs⟩

theorem unique_zero (hh : Soft p) (he : p.field.eval m=0) (hy : p.A≤m.2)
    (hf : p.field.eval x=0) (hx : p.A≤x.2) : x=m := by
  obtain ⟨_,h₁,h₂,_⟩ := zero_form w he
  obtain ⟨_,h₃,h₄,_⟩ := zero_form w hf
  have hs := w.unique hx h₄ (h.cap_zero w hh hf hx).1.le hy h₂ (h.cap_zero w hh he hy).1.le
  exact Prod.ext (by rw [h₃,hs,h₁]) hs

theorem split_zero (hh : Short p) (he : p.field.eval m=0) (hy : p.A≤m.2)
    (hf : p.field.eval x=0) : x.2<0 ∨ x=m := by
  rcases lt_or_gt_of_ne (zero_form w hf).1 with hx|hx
  · exact .inl hx
  apply Or.inr
  apply h.unique_zero w hh.soft he hy hf
  exact le_of_not_gt (fun e => (hh x.2 ⟨hx,e⟩).ne' (zero_form w hf).2.2.1)

theorem pure (hh : Short p) : Bautin.Sky.Pure (model p) := by
  intro x he
  rw [←evalu] at he
  rw [←determinant]
  rcases lt_or_gt_of_ne (zero_form w he).1 with hx|hx
  · exact (h.lower_zero w he hx).2.1
  exact (h.cap_zero w hh.soft he (le_of_not_gt (fun e => (hh x.2 ⟨hx,e⟩).ne' (zero_form w he).2.2.1))).2

theorem finite (hh : Short p) (he : p.field.eval m=0) (hy : p.A≤m.2) (ht : p.field.trace m≠0) :
    ¬badFinite (model p) := by
  rintro ⟨x,hx,hd|⟨_,hd⟩⟩
  · exact (h.pure w hh x hx).ne' hd
  rw [←trace] at hd
  rw [←evalu] at hx
  rcases h.split_zero w hh he hy hx with hv|rfl
  · exact (h.lower_zero w hx hv).2.2.ne hd
  exact ht hd

end Box
end Chambers.Ascend
