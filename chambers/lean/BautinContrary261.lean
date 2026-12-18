import BautinTravel261
import EscapePair261

/-! A force mismatch between the two wings has the opposite
sign to the velocity mismatch on a rising flight. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open FourCycles.Saddle (height heightD left right left_spec right_spec W)
open Wheel.Energy (Escape)
variable {p : Params} {X : ℝ → ℝ} {b l r : ℝ}

def Mismatch (p : Params) := ∀ l r, 0<l → l<p.A → p.A<r →
  height p l=height p r → W p l≠W p r

theorem Flight.escape (u : Flight p) (h : p.saddleRange) (hb : 0<b)
    (hc : ContinuousOn X (Icc 0 b)) (hz : X 0=p.A)
    (hr : ∀ t∈Ioc 0 b, 0<X t ∧ X t≠p.A ∧ HasDerivAt X (heightD p (X t))⁻¹ t) :
    Escape (W p ∘ X) (u.velocity ∘ X) b := by
  have hv (t) (ht : t∈Icc 0 b) : 0<X t := by
    rcases eq_or_lt_of_le ht.1 with rfl|hh
    · rw [hz]; exact h.1
    exact (hr _ ⟨hh,ht.2⟩).1
  refine ⟨hb,fun t ht => (u.cont (hv _ ht)).comp_continuousWithinAt (hc _ ht),?_,
    fun _ ht => u.live (hv _ ht),?_⟩
  · intro t ht
    obtain ⟨ha,hn,hd⟩ := hr _ ht
    exact ((FourCycles.Saddle.TwoArcs.force_cont h.2.2.2 ha hn).comp hd.continuousAt).continuousWithinAt
  intro t ht
  obtain ⟨ha,hn,hd⟩ := hr _ (Ioo_subset_Ioc_self ht)
  have hk : heightD p (X t) ≠ 0 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact (FourCycles.Saddle.heightD_left p ha h).ne
    exact (FourCycles.Saddle.heightD_right p ha h).ne'
  apply ((u.energy h ha hn).comp _ hd).congr_deriv
  simp only [comp_apply];field_simp

theorem Flight.contrary (u : Flight p) (h : p.saddleRange) (hW : Mismatch p)
    (hl : 0<l) (hlA : l<p.A) (hAr : p.A<r) (he : height p l=height p r) :
    (W p r-W p l)*(u.velocity r-u.velocity l)<0 := by
  have hb := FourCycles.Saddle.height_pos p h hl hlA.ne
  have s := u.escape h hb (FourCycles.Saddle.left_cont p h hl hlA)
    (FourCycles.Saddle.left_zero p h) (fun t ht => by
      obtain ⟨h₁,h₂,_,hd⟩ := left_spec p h hl hlA ht
      exact ⟨hl.trans_le h₁,h₂.ne,hd⟩)
  have t := u.escape h (he ▸ hb) (FourCycles.Saddle.right_cont p h hAr)
    (FourCycles.Saddle.right_zero p h) (fun v hv => by
      obtain ⟨h₁,_,_,hd⟩ := right_spec p h hAr hv
      exact ⟨h.1.trans h₁,h₁.ne',hd⟩)
  rw [←he] at t
  have he₀ : (u.velocity ∘ left p) 0=(u.velocity ∘ right p) 0 := by
    simp [FourCycles.Saddle.left_zero p h,FourCycles.Saddle.right_zero p h]
  have hne : ∀ x∈Ioc 0 (height p l), (W p ∘ left p) x ≠ (W p ∘ right p) x := by
    intro x hx
    obtain ⟨ha,hb,he₁,_⟩ := left_spec p h hl hlA hx
    obtain ⟨hc,_,he₂,_⟩ := right_spec p h hAr (he ▸ hx)
    exact hW _ _ (hl.trans_le ha) hb hc (he₁.trans he₂.symm)
  have hl' := FourCycles.Saddle.left_inv p h hl hlA.le
  have hr' := FourCycles.Saddle.right_inv p h hAr.le
  rw [←he] at hr'
  rcases lt_or_gt_of_ne (hW _ _ hl hlA hAr he) with hg|hg
  · have hh := t.less_at s he₀.symm hne (by simpa [hl',hr'] using hg)
    simp only [comp_apply,hl',hr'] at hh
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hg) (sub_neg.mpr hh)
  have hh := s.less_at t he₀ (fun x hx => (hne x hx).symm) (by simpa [hl',hr'] using hg)
  simp only [comp_apply,hl',hr'] at hh
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hg) (sub_pos.mpr hh)
end Chambers.Bautin.Sky
