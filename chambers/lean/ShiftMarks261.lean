import ShiftForce261
import TwinRaise261
import DuplexFrames261

/-! Secant shifts through four simple equilibria. The first component
vanishes on either the secant or the line of the saddles. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t : ℝ} {p : Plane} {K : Set Plane}

structure RailData (a : Pair) : Prop where
  good : a.Good
  skew : a.μ ≠ 0
  cross : 0<a.cross
  delta : Chambers.delta (a.form 0)≠0

theorem RailData.inf (h : a.RailData) (e : ℝ) :
    ¬badInfinity (a.form e) ∧ leadingTag (a.form e)=0 := by
  obtain ⟨hl,hr⟩ := a.vacant_degree h.good h.cross e
  exact ⟨infinity_regular hr ((a.delta_eq 0 e).trans_ne h.delta),hl⟩

theorem RailData.simple (h : a.RailData) (e : ℝ) : SimpleZeros (a.form e) := by
  rintro ⟨x,y⟩ hp
  by_cases hy : y=0
  · subst y;exact (a.regular_axis h.good (a.axis h.good hp rfl)).ne'
  exact (a.saddle h.good h.cross hp hy).ne

theorem RailData.marks (h : a.RailData) (hp : vel (a.form e) p=0)
    (hd : 0<det (a.form e) p) : p=(1,0) ∨ p=(-1,0) := by
  obtain ⟨x,y⟩ := p
  have hy : y=0 := by
    by_contra hn
    exact (a.saddle h.good h.cross hp hn).not_ge hd.le
  subst y
  rcases sq_eq_one_iff.mp (a.axis h.good hp rfl) with he|he
  · exact .inl (Prod.ext he rfl)
  exact .inr (Prod.ext he rfl)

theorem RailData.mark_finite (h : a.RailData) (hi : i^2=1) (e : ℝ) :
    (zeros (a.atMark i e)).Finite :=
  Zeros.finite (leading_of_good_infinity (Frames.transport (a.frame hi e) (h.inf e).1))
    (simple_push (a.frame hi e) (h.simple e))

theorem mark_index (h : a.Good) (hi : i^2=1) (e : ℝ) :
    0 < det (a.atMark i e) 0 := by
  rw [←base hi,((a.frame hi e).eigenvalues _).2]
  exact a.regular_axis h hi

theorem mark_trace (hi : i^2=1) (e : ℝ) :
    tr (a.atMark i e) 0 = tr (a.form e) (i,0) := by
  rw [←base hi,((a.frame hi e).eigenvalues _).1]

theorem mark_shift (a : Pair) (hi : i^2=1) (e t : ℝ) :
    Rail.Shift (a.atMark i t) (a.atMark i e) (e-t) := by
  intro p
  rw [a.spec hi,a.spec hi]
  ext <;> simp;ring

theorem rotates (h : a.Good) (hi : i^2=1) (ht : t≤e)
    (hs : 0≤tr (a.form t) (i,0)) (hf : tr (a.form e) (i,0)^2<4*det (a.form e) (i,0)) :
    Rotor (a.atMark i t) := by
  refine rotor_push (a.root hi) ?_ (a.frame hi t) (base hi) (a.aligned h hi t)
  rw [Node.Focus,trace_jac,determinant_jac,a.index,a.rate]
  rw [a.rate] at hs
  rw [a.index,a.rate] at hf
  nlinarith only [hs,ht,hf]

theorem RailData.powers (h : a.RailData) (hi : i^2=1) (ht : t<e)
    (hs : 0<tr (a.form t) (i,0)) (hg : Guard (a.atMark i e) K)
    (hk : ∀ p∈rim K,vel (a.atMark i e) p=0 → det (a.atMark i e) p<0) :
    Tests.At (a.form t) (i,0) := by
  let b := a.rail h.good h.skew hi e
  have he : 0<tr (a.atMark i e) 0 := by rw [mark_trace hi,a.rate];rw [a.rate] at hs;linarith
  have hz : vel (a.atMark i t) 0=0 := by rw [←base hi,(a.frame hi t).forward,a.root hi,act_zero,base hi]
  have hs' := (mark_trace (a:=a) hi t).symm ▸ hs
  have hd := mark_index h.good hi t
  have hu := b.part hg hk (sub_nonneg.mpr ht.le) (a.mark_shift hi e t)
  have ha := inward_rotor hg.toRotor he hz hd hs'
    (Filter.Eventually.mono ((inner_open hg.finiteSize.isClosed).mem_nhds hg.origin) (fun _ hp => hu _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩ := hg.winds_within ha ⟨hz,hd,hs'⟩ hu (h.mark_finite hi e)
  have hh (p : Plane) (hp : p ∈ closure (inner K)) (hv : vel (a.atMark i t) p=0) :=
    b.untouched hg hk (sub_pos.mpr ht) (a.mark_shift hi e t) (a.good_axis h.good hi e) hp hv
  obtain ⟨G,hG,hp⟩ := hz'.loop (h.mark_finite hi t) (fun _ hp hv => hz'.outside (hh _ (hw hp) hv ▸ hp))
  have hv : Tests.At (a.atMark i t) 0 :=
    ⟨hz,hd,.inr ⟨G,hG,hg.center (hp.trans hw) hG (fun _ hp => hh _ (subset_closure hp))⟩⟩
  have hm := hv.push (a.frame hi t).inverse
  rw [←base hi,act_add,inv_act _ _ (a.frame hi t).nonsingular] at hm
  simpa using hm

theorem RailData.lift (h : a.RailData) (hi : i^2=1) (ht : t<e)
    (hs : 0<tr (a.form t) (i,0)) (he : Tests.At (a.form e) (i,0)) :
    Tests.At (a.form t) (i,0) := by
  have hh : 0 < tr (a.form e) (i,0) := by rw [a.rate];rw [a.rate] at hs;linarith only [ht,hs]
  have hr := rotates h.good hi le_rfl hh.le
    (by simpa only [field_trace,field_det] using (Duplex.good he).2)
  have hj := he.push (a.frame hi e)
  rw [base hi] at hj
  obtain ⟨G,hG,hS⟩ := hj.showUp.resolve_left (by rw [field_trace,mark_trace hi];exact hh.ne')
  have hv := RegularRim.of_orbit hG
  exact h.powers hi ht hs (periodic_guard hr (mark_index h.good hi e) hG hS) (fun _ hp hz => (hv _ hp hz).elim)
end Chambers.Twin.Pair