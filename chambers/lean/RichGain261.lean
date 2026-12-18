import RichJet261
import RichPast261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Cut Wheel
open Glide (I Q F T force)
variable {P : Base} {p : Plane} {K : Set Plane}

theorem den_peg (ha : 0<P.a) : den P (1,0)≠0 := by simp [den,Q,I,T,ha.ne']
theorem free_den (h : Sectorial P) (hg : Guard P.W K) (hp : p∈rim K) : den P p≠0 := by
  intro he
  have hh : vel P.W p=0 := by
    unfold den at he
    have hu : I P p=0 := by nlinarith only [he,sq_nonneg (Q P p)]
    have hv : Q P p=0 := by nlinarith only [he,sq_nonneg (I P p)]
    rw [Glide.force];simp [F,hu,hv]
  rw [h.knot K hg p hp hh] at he
  exact den_peg h.pos he

theorem bonus_eq (hx : axis P p=0) : bonus P p=spin P.W p := by
  rw [bonus,hx,spin,Glide.force]
  unfold axis wedge at *
  linear_combination (F P p).2*hx

theorem ca (P : Base) : Continuous (fun w:ℝ×Plane=>amount P w.1 w.2) := by
  unfold amount bonus axis Glide.divF F Q T I;fun_prop
theorem enough (h : Sectorial P) (hd : 0<P.d) (hg : Guard P.W K) :
    ∃e,∀p∈rim K,0<amount P e p := by
  have hh : ∀ᶠ e in 𝓝 (0:ℝ),∀p∈rim K,0<e → 0<amount P e p := by
    apply hg.compact_rim.eventually_forall_of_forall_eventually
    intro p hp
    by_cases hx : axis P p=0
    · have hs : 0<bonus P p := by
        rw [bonus_eq hx]
        apply (hg.moving hp).resolve_right
        intro he
        rw [h.knot K hg p hp he] at hx
        simp [axis] at hx
      have hc : Continuous (fun w:ℝ×Plane=>bonus P w.2) := by unfold bonus axis Glide.divF F Q T I;fun_prop
      filter_upwards [(hc.continuousAt (x:=(0,p))).eventually_const_lt hs] with z hz he
      exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _)) (mul_pos he hz)
    have ht : 0<amount P 0 p := by simp [amount,mul_pos hd (sq_pos_of_ne_zero hx)]
    exact (((ca P).continuousAt (x:=(0,p))).eventually_const_lt ht).mono (fun _ h _=>h)
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hq⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,fun p hp=>hq p hp he⟩
end Chambers.Sct.Rich