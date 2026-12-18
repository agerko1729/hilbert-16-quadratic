import ShiftWeak261
import DuplexMode261

/-! Exhaust all finite and boundary pivots at an attracting simple
weak mark accompanied by a source. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Node.Elliptic (direct_tags same_testable)
variable {a : Pair} {e : ℝ}

theorem RailData.no_weak_guard (h : a.RailData) (ha : angularTag (a.form e)=1)
    (ht : tr (a.form e) (1,0)=0) (hb : 0<tr (a.form e) (-1,0))
    (hf : Hopf.first (a.form e) (1,0)<0) (K : Set Plane) :
    ¬Guard (a.atMark 1 e) K := by
  intro hK
  have hi : (1:ℝ)^2=1 := by norm_num
  have hj : (-1:ℝ)^2=1 := by norm_num
  have hc := a.frame hi e
  obtain ⟨hs,hg⟩ := h.inf e
  obtain ⟨hg',ha'⟩ := direct_tags hc hs (by rw [direct];exact zero_lt_one)
  have hs' := Frames.transport hc hs
  have hh := simple_push hc (h.simple e)
  let p := act (reflect 1) (-1,0)+(-1,0)
  have hv := same_testable hh hs' (mark_index h.good hi e)
    (show p≠0 by norm_num [p,act,reflect]) (show vel _ p=0 by rw [hc.forward,a.root hj,act_zero])
    ((hc.eigenvalues (-1,0)).2.symm ▸ a.regular_axis h.good hj) ((hc.eigenvalues (-1,0)).1.symm ▸ hb)
  exact hv.no_wall hK hh (mark_index h.good hi e) ((mark_trace hi e).trans ht) hs'
    (hg'.symm.trans hg) (ha'.symm.trans ha) (by rw [first_at];exact hf)

theorem RailData.clean (h : a.RailData) (ha : angularTag (a.form e)=1)
    (ht : tr (a.form e) (1,0)=0) (hb : 0<tr (a.form e) (-1,0))
    (hf : Hopf.first (a.form e) (1,0)<0) : Hopf.Clean (a.form e) (1,0) := by
  have hi : (1:ℝ)^2=1 := by norm_num
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have ho := h.first_no_other ht hb hf
  have hn := h.no_weak_guard ha ht hb hf
  have hm := mark_index h.good hi e
  refine ⟨a.root hi,hd,ht,h.simple _,(h.inf _).1,?_,?_,?_⟩
  · apply h.ahead hi _ ho.safe
    apply Safe.pull hc
    rw [base hi]
    exact fun K hK _ => hn K (hK.guard hr hm)
  · intro z T hz
    have hG := hz.projects
    have hs := h.located hi ho.none _ hG
    have hv := FourCycles.Conjugacy.surrounds_map hc.conjugacy.map hs
    change FourCycles.Surrounds _ (act (reflect 1) (1,0)+(-1,0)) at hv
    rw [base hi] at hv
    exact hn _ (periodic_guard hr hm (hc.conjugacy.periodic hG) hv)
  intro p hp hd he
  exact (h.marks hp hd).resolve_right (fun hh => hb.ne' (hh ▸ he))

end Chambers.Twin.Pair