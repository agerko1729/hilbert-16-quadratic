import ShiftMarks261
import DuplexPicture261

/-! Two positive marks of the same stability cannot both trap a
periodic orbit or a circuit guarded by a radial rim. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i j e t : ℝ} {K : Set Plane}

theorem RailData.no_second (h : a.RailData) (hi : i^2=1) (hj : j^2=1) (hn : i≠j)
    (hs : 0<tr (a.form e) (i,0)) (hr : 0<tr (a.form e) (j,0))
    (hp : Tests.At (a.form e) (i,0)) (hg : Guard (a.atMark j e) K)
    (hk : ∀ p∈rim K,vel (a.atMark j e) p=0 → det (a.atMark j e) p<0) : False := by
  rw [a.rate] at hs hr
  obtain ⟨t,ht,ht'⟩ := exists_between (show max (-a.β*i) (-a.β*j)<e by exact max_lt (by linarith) (by linarith))
  have hs : 0 < tr (a.form t) (i,0) := by rw [a.rate];linarith only [(max_lt_iff.mp ht).1]
  have hr : 0 < tr (a.form t) (j,0) := by rw [a.rate];linarith only [(max_lt_iff.mp ht).2]
  have h₁ := h.lift hi ht' hs hp
  have h₂ := h.powers hj ht' hr hg hk
  exact (Duplex.opposed h₁ h₂ (fun hh => hn (congrArg Prod.fst hh)) (h.inf t).1 (h.inf t).2 hs.ne' hr.ne').not_ge
    (mul_pos hs hr).le

structure Absent (f : Coeff) (p : Plane) : Prop where
  safe : Node.Focus (jac f p) → Safe f p
  none : ¬Tests.At f p

theorem absent (h : a.Good) (hi : i^2=1) (hs : tr (a.form e) (i,0)≠0)
    (hn : ∀ K,Guard (a.atMark i e) K →
      (∀ p∈rim K,vel (a.atMark i e) p=0 → det (a.atMark i e) p<0) → False) :
    Absent (a.form e) (i,0) := by
  have hr (hf : Node.Focus (jac (a.form e) (i,0))) :=
    rotor_push (a.root hi) hf (a.frame hi e) (base hi) (a.aligned h hi e)
  refine ⟨?_,?_⟩
  · intro hf
    apply Safe.pull (a.frame hi e)
    rw [base hi]
    exact fun _ hk _ => hn _ (hk.guard (hr hf) (mark_index h hi e)) (fun p hp => hk.knots _ hp.1)
  intro ha
  have hf : Node.Focus (jac (a.form e) (i,0)) := by
    rw [Node.Focus,trace_jac,determinant_jac]
    simpa only [field_trace,field_det] using (Duplex.good ha).2
  have he := ha.push (a.frame hi e)
  rw [base hi] at he
  obtain ⟨G,hG,hS⟩ := he.showUp.resolve_left (by rwa [field_trace,mark_trace hi])
  have hv := RegularRim.of_orbit hG
  exact hn _ (periodic_guard (hr hf) (mark_index h hi e) hG hS) (fun _ hp hz => (hv _ hp hz).elim)

theorem RailData.excludes (h : a.RailData) (hi : i^2=1) (hj : j^2=1) (hn : i≠j)
    (hs : 0<tr (a.form e) (i,0)) (hr : 0<tr (a.form e) (j,0))
    (hp : Tests.At (a.form e) (i,0)) : Absent (a.form e) (j,0) :=
  absent h.good hj hr.ne' (fun _ hg hk => h.no_second hi hj hn hs hr hp hg hk)

theorem RailData.outward (h : a.RailData) (hi : i^2=1) (ht : e<t) (hu : a.form e ∈ U)
    (hs : 0<tr (a.form e) (i,0)) (hn : ¬occupied (a.form e) (i,0)) :
    Absent (a.form t) (i,0) := by
  have ht' : 0<tr (a.form t) (i,0) := by rw [a.rate];rw [a.rate] at hs;linarith only [hs,ht]
  apply absent h.good hi ht'.ne'
  intro K hg hk
  have he := (h.powers hi ht hs hg hk).showUp
  obtain ⟨G,hG,hS⟩ := he.resolve_left (by rw [field_trace];exact hs.ne')
  exact hn ⟨G,Return.orbit_isolated (nonneutral hu) hG,(field_eval _ _).trans (a.root hi),hS⟩
end Chambers.Twin.Pair