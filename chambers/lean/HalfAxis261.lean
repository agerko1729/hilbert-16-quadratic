import HalfSpiral261
import ReciprocalMark261
import PivotRound261

/-! Inward trapping on a one-sided supporting star. The witnesses
track finite and infinite endpoints of every ray simultaneously. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Sense
variable {f g F G : Coeff} {p u : Plane} {N : Network f} {M : Matrix2} {K : Set Plane}

def Star (p : Plane) (K : Set Plane) : Set Plane :=
  K ∪ {q | ∀ t ∈ Icc (0:ℝ) 1, p + t • (q-p) ∉ K}

structure Span (p : Plane) (K : Set Plane) (S : Set Space) : Prop where
  sub : ∀ q ∈ K, up q ∈ S
  rays : ∀ v ≠ 0, extendsRay p K v ∨ ∃ t > (0:ℝ), (t • v,0) ∈ S

theorem network_span (h : N.Pivot p) (hn : ∀ q ∈ N.knots, q.2 = 0) (hs : N.Away (1,0)) :
    ∃ K, AxisWeb f p K ∧ Span p K N.support := by
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := spherical_tracks (N.go a ha a ha)
  let K := up ⁻¹' S
  have hK (q : Space) (hq : q ∈ S) (hw : 0 < q.2) : affine q ∈ K := by
    change up (affine q) ∈ S
    rwa [up_affine (N.disk_mem (hS.sub hq)) hw]
  have hfocus : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h.focus
  have he (q : Plane) (hq : q ∈ K) :
      0 < (jac f p).1.2*wedge (q-p) (vel f q) ∧ localArc f K q := by
    have ho : up q ∉ N.knots := fun hq => (up_pos q).ne' (hn _ hq)
    obtain ⟨i,j,z,e,he,t,ht⟩ := hS.curve (up q) hq ho
    have hw : 0 < (z t).2 := by rw [ht]; exact up_pos _
    have hj := h.affine_angular e t hw
    have hb : affine (z t) = q := by rw [ht,affine_up]
    rw [hb] at hj
    refine ⟨hj,?_⟩
    rw [←hb]
    apply (at_range e.orbit (e.orbit.height_pos hw) t).mono
    rintro _ ⟨s,rfl⟩
    exact hK _ (he (mem_range_self _)) (e.orbit.height_pos hw s)
  have hs' : Span p K N.support := by
    refine ⟨fun _ hq => hS.sub hq,?_⟩
    intro v hv
    obtain ⟨q,hq,t,ht,he⟩ := hS.ray h hv
    rcases (N.disk_mem (hS.sub hq)).2.eq_or_lt with hz|hw
    · have hh : q.1 = t • v := by simpa [vector,←hz] using he
      exact .inr ⟨t,ht,by rw [←hh,hz]; exact hS.sub hq⟩
    left
    refine ⟨t/q.2,div_pos ht hw,?_⟩
    have h₁ : q.1 = q.2 • p + t • v := by unfold vector at he; rw [←he]; abel
    have h₂ : p + (t/q.2) • v = affine q := by
      unfold affine
      rw [h₁]
      ext <;> simp <;> field_simp
    rw [h₂]
    exact hK _ hq hw
  refine ⟨K,?_,hs'⟩
  refine ⟨h.zero,hfocus,hS.size.isClosed.preimage continuous_up,fun q hq => (he q hq).1,
    fun q hq => (he q hq).2,?_⟩
  intro v hv
  obtain ⟨q,hq,t,ht,he⟩ := hS.ray h hv
  rcases (N.disk_mem (hS.sub hq)).2.eq_or_lt with hz|hw
  swap
  · left
    refine ⟨t/q.2,div_pos ht hw,?_⟩
    have h₁ : q.1 = q.2 • p + t • v := by unfold vector at he; rw [←he]; abel
    have h₂ : p + (t/q.2) • v = affine q := by
      unfold affine
      rw [h₁]
      ext <;> simp <;> field_simp
    rw [h₂]
    exact hK _ hq hw
  have h₁ : q.1 = t • v := by simpa [vector,←hz] using he
  have ha := hs _ (hS.sub hq) hz.symm
  right
  refine ⟨?_,?_⟩
  · intro h'
    simp [wedge,h₁,h'] at ha
  have hh : 0 ≤ Network.sense f p * ang f q.1 := by
    rcases hS.sub hq with hq'|⟨i,j,z,e,s,rfl⟩
    · have h' : q = (q.1,0) := Prod.ext rfl hz.symm
      have h₀ := N.isSaddle hq'
      rw [h'] at h₀
      rw [(Equator.data h₀).2.2.1,mul_zero]
    have h' := (h.turning e s).le
    simpa [Sense.speed,vector,←hz] using h'
  rw [h₁,show ang f (t • v) = t^3*ang f v by simp [ang,hom]; ring,mul_left_comm] at hh
  exact nonneg_of_mul_nonneg_right hh (pow_pos ht _)

theorem orbit_span {z : ℝ → Space} {T : ℝ} (h : ClosedOrbit f z T) :
    ∃ p K, AxisWeb f p K ∧ FourCycles.Surrounds (range (affine ∘ z)) p ∧ Span p K (range z) := by
  obtain ⟨p,hp,hd,hm,_⟩ := h.encloses
  let K := range (affine ∘ z)
  have hr (v : Plane) (hv : v ≠ 0) : extendsRay p K v := by
    obtain ⟨B,hB⟩ := FourCycles.Frame.exists_frame v hv
    let D : FourCycles.Frame := ⟨-B.w,B.v,by
      have e := B.det
      simp only [FourCycles.wedge,Prod.fst_neg,Prod.snd_neg] at *
      linarith⟩
    obtain ⟨k,hk,a,ha⟩ := D.surrounds_ray hm 1 (by norm_num)
    refine ⟨k,hk,a,?_⟩
    calc
      _ = D.point (D.x p) (D.y p+1*k) := ha
      _ = D.point (D.x p) (D.y p) + k • D.w := by ext <;> simp [FourCycles.Frame.point] <;> ring
      _ = _ := by rw [D.point_xy,show D.w = v from hB]
  obtain ⟨_,hK⟩ := round_orbit h
  refine ⟨p,K,⟨hp,?_,hK.size.isClosed,?_,?_,fun v hv => .inl (hr v hv)⟩,hm,?_,
    fun v hv => .inl (hr v hv)⟩
  · rwa [Node.Focus,trace_jac,determinant_jac]
  · exact fun _ hq => turns_on_orbit h.projects hp hm hq
  · rintro _ ⟨t,rfl⟩
    exact at_range h.toTrajectory h.interior t
  rintro _ ⟨t,rfl⟩
  exact ⟨t,(up_affine (h.mem t) (h.interior t)).symm⟩

def side (a b c : ℝ) (q : Space) := a*q.1.1+b*q.1.2+c*q.2

theorem Span.side_star {S : Set Space} {a b c : ℝ} (h : Span p K S)
    (hs : ∀ q ∈ S, 0 < side a b c q) (hp : 0 < side a b c (p,1)) :
    ∀ q ∈ Star p K, 0 < side a b c (q,1) := by
  have hK (q : Plane) (hq : q ∈ K) : 0 < side a b c (q,1) := by
    have hh := hs _ (h.sub _ hq)
    have hw := up_pos q
    have he := affine_up q
    have ha := (div_eq_iff hw.ne').mp (show (up q).1.1/(up q).2 = q.1 from congrArg Prod.fst he)
    have hb := (div_eq_iff hw.ne').mp (show (up q).1.2/(up q).2 = q.2 from congrArg Prod.snd he)
    unfold side at *
    rw [ha,hb] at hh
    apply pos_of_mul_pos_left _ hw.le
    linarith only [hh]
  rintro q (hq|hq)
  · exact hK _ hq
  rcases eq_or_ne q p with rfl|hne
  · exact hp
  rcases h.rays (q-p) (sub_ne_zero.mpr hne) with ⟨r,hr,hm⟩|⟨r,hr,hm⟩
  · have hbig : 1 < r := lt_of_not_ge fun he => hq r ⟨hr.le,he⟩ hm
    have hh := hK _ hm
    have hj := mul_pos (sub_pos.mpr hbig) hp
    apply pos_of_mul_pos_right _ hr.le
    simp only [side,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_sub,Prod.snd_sub] at hh hj ⊢
    linarith only [hh,hj]
  have hh := hs _ hm
  have hj := mul_pos hr hp
  apply pos_of_mul_pos_right _ hr.le
  simp only [side,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub] at hh hj ⊢
  linarith only [hh,hj]

end Chambers.Wheel
