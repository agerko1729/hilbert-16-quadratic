import SctWallEdge261

/-! The backwards angular double-root motion reaches
    negative saddle trace or a finite collision. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Sct (Base)
variable (m : Motion)

def hits (s : ℝ) := 0<s ∧ ∀ t∈Ico 0 s, m.clearEdge t
structure Collision (s : ℝ) : Prop where
  hits : m.hits s
  trace : 0≤m.D (-s)
  high : 1<m.A (-s)
  slope : 0<m.T (-s)
  other : m.R (-s)<0
  first : (m.edge s).first<0
  zero : m.margin (-s)=0
  speed : 0<m.speed (-s)

theorem cMargin : Continuous m.margin := continuous_iff_continuousAt.mpr fun x => (m.margin_diff x).continuousAt

variable {m} {s : ℝ}

theorem finite_edge (ha : m.clearEdge 0) : ∃ s, m.hits s ∧ ¬m.clearEdge s := by
  let v := |m.K|+1
  have hv : 0<v := by unfold v;positivity
  have he : ¬m.clearEdge v := by
    rintro ⟨hg,_⟩
    have hp : m.D (-v)*m.T (-v)<m.K := sub_pos.mp ((m.speed_id _) ▸
      mul_pos (by positivity) (speed_edge hg))
    have ht : v<m.T (-v) := by have hi:=ha.2.2.1;unfold T at *;linarith only [hi]
    have hx : m.K<m.T (-v)^2 := by
      have hz := le_abs_self m.K
      have hw : |m.K|+1<m.T (-v) := ht
      linarith only [hw,hz,sq_nonneg (m.T (-v)-1/2)]
    have hb:=hg.bpos;unfold B at hb
    linarith only [hb,hp,hx]
  let S := Icc 0 v ∩ {x | m.clearEdge x}ᶜ
  have hc : IsCompact S := isCompact_Icc.inter_right m.openEdge.isClosed_compl
  obtain ⟨s,⟨hs,h⟩,hm⟩ := hc.exists_isLeast ⟨v,⟨hv.le,le_rfl⟩,he⟩
  refine ⟨s,⟨hs.1.lt_of_ne (fun e=>h (e ▸ ha)),?_⟩,h⟩
  intro t ht
  by_contra hn
  exact ht.2.not_ge (hm ⟨⟨ht.1,ht.2.le.trans hs.2⟩,hn⟩)

theorem hits.limits (h : m.hits s) :
    0<m.T (-s) ∧ m.R (-s)<0 ∧ (m.edge s).first<0 := by
  have he:=h.2 0 ⟨le_rfl,h.1⟩
  have hD : StrictAntiOn (fun x => m.D (-x)) (Icc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (m.cD.comp continuous_neg).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [Function.comp_def,(m.flow_edge x).deriv]
    exact neg_neg_of_pos (speed_edge (h.2 x (Ioo_subset_Ico_self hx)).1)
  have hd:=hD (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1
  have hF : StrictAntiOn (fun x => (m.edge x).first) (Icc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (Base.cont_first.comp m.cEdge).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [Function.comp_def,(m.first_rate x).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (h.2 x (Ioo_subset_Ico_self hx)).2.1) (by positivity)
  have ht : m.T (-0)<m.T (-s) := by unfold T;linarith only [h.1]
  refine ⟨he.2.2.1.trans ht,?_,(hF (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1).trans he.2.2.2.2⟩
  have hr:=he.2.2.2.1;unfold R at hr ⊢
  linarith only [hd,ht,hr]

theorem hits.closing (h : m.hits s) (hl : ∀ t∈Ico 0 s, 0≤m.D (-t))
    (hv : ¬m.clearEdge s) : m.Collision s := by
  have he : s∈closure (Ico 0 s) := by rw [closure_Ico h.1.ne];exact right_mem_Icc.mpr h.1.le
  have hd : 0≤m.D (-s) := closure_minimal hl (isClosed_le continuous_const (m.cD.comp continuous_neg)) he
  have hn : 0≤m.speed (-s) := closure_minimal (fun t ht => (speed_edge (h.2 t ht).1).le)
    (isClosed_le continuous_const (m.cSpeed.comp continuous_neg)) he
  have hg : 0≤m.margin (-s) := by
    apply closure_minimal _ (isClosed_le continuous_const (m.cMargin.comp continuous_neg)) he
    intro t ht
    have hw:=(h.2 t ht).1.2
    change 0≤m.margin (-t)
    unfold margin;linarith only [hw]
  obtain ⟨ht,hr,hf⟩ := h.limits
  have ha : 1<m.A (-s) := by
    have h₁:=m.speed_id (-s)
    have h₂ : 3*(m.A (-s)+m.R (-s)*m.T (-s)-1)=m.K-m.D (-s)*m.T (-s) := by unfold A R B;ring
    linarith only [h₁,h₂,mul_nonneg (by positivity : 0≤1+m.T (-s)^2) hn,mul_neg_of_neg_of_pos hr ht]
  have hz : m.margin (-s)=0 := by
    apply le_antisymm _ hg
    by_contra! hp
    apply hv
    apply clear_of_gap _ hd hr ht hf
    exact ⟨zero_lt_one.trans ha,by unfold margin at hp;linarith only [hp]⟩
  refine ⟨h,hd,ha,ht,hr,hf,hz,hn.lt_of_ne ?_⟩
  intro e
  have h₁:=m.value_id (-s)
  have h₂:=m.grad_id (-s)
  rw [←e] at h₁ h₂
  have he : m.grad (-s) (m.T (-s))^2=0 := by
    unfold grad quad margin at *
    linear_combination (4*m.A (-s)/3)*h₁-hz
  rw [sq_eq_zero_iff.mp he] at h₂
  linarith only [h₂,mul_neg_of_pos_of_neg (by positivity : 0<1+m.T (-s)^2) hr]

theorem stop_edge (ha : m.clearEdge 0) :
    (∃ s, 0≤s ∧ (∀ t∈Icc 0 s, m.clearEdge t) ∧ m.D (-s)<0) ∨ ∃ s,m.Collision s := by
  obtain ⟨s,h,hv⟩:=finite_edge ha
  by_cases he : ∀ t∈Ico 0 s,0≤m.D (-t)
  · exact .inr ⟨s,h.closing he hv⟩
  push Not at he
  obtain ⟨t,ht,hh⟩:=he
  exact .inl ⟨t,ht.1,fun x hx=> h.2 x ⟨hx.1,hx.2.trans_lt ht.2⟩,hh⟩
end Chambers.SecWeak.Contact.Motion