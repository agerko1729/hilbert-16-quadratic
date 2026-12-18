import Physical261
import FourCycles.Peaks

/-! Three collinear points with the same transverse ordinate cannot be
distinct, in any frame whose horizontal direction is an angular root.
This bounds oscillations independently of the period and diameter. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers

theorem ClosedOrbit.distinct {f : Coeff} {z : ℝ → Space} {T a b : ℝ}
    (h : ClosedOrbit f z T) (hab : a < b) (hl : b-a < T) : z a ≠ z b := by
  intro he
  have hs : (fun t => z (t+(b-a))) = z :=
    (h.toTrajectory.shift _).unique h.toTrajectory (s:=a) (by simpa using he.symm)
  have hh := h.minimal (sub_pos.mpr hab) (congrFun hs)
  exact hl.not_ge hh

namespace Oscillation
open FourCycles (Field Frame Loop)

theorem same_level {F : Field} (B : Frame) (L : Loop F) (hB : F.T B.v = 0)
    {p q r : Plane} (hp : p ∈ range L.z) (hq : q ∈ range L.z) (hr : r ∈ range L.z)
    (he : B.y p = B.y q) (he' : B.y p = B.y r) : p = q ∨ p = r ∨ q = r := by
  obtain ⟨s⟩ := B.nonempty_span L hB
  let P := L.z '' Icc s.a s.b
  let Q := L.z '' Icc s.b s.c
  have cover : ∀ x ∈ range L.z, x ∈ P ∨ x ∈ Q := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨y,hy,heq⟩ := s.periodic.exists_mem_Ico (sub_pos.mpr (s.ab.trans s.bc)) t s.a
    rw [heq]
    rcases le_total y s.b with ha|hb
    · exact .inl ⟨y,⟨hy.1,ha⟩,rfl⟩
    · exact .inr ⟨y,⟨hb,by linarith [hy.2]⟩,rfl⟩
  have h₁ : InjOn B.y P := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg L.z (s.mono.injOn hx hy h)
  have h₂ : InjOn B.y Q := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg L.z (s.anti.injOn hx hy h)
  have he'' : B.y q = B.y r := he.symm.trans he'
  rcases cover _ hp with h|h <;> rcases cover _ hq with k|k <;>
    rcases cover _ hr with l|l
  all_goals first
    | exact .inl (h₁ h k he)
    | exact .inl (h₂ h k he)
    | exact .inr (.inl (h₁ h l he'))
    | exact .inr (.inl (h₂ h l he'))
    | exact .inr (.inr (h₁ k l he''))
    | exact .inr (.inr (h₂ k l he''))

def test (v : Plane) (c : ℝ) (z : Space) : ℝ :=
  v.1*z.1.2 - v.2*z.1.1 - c*z.2

theorem test_cont (v : Plane) (c : ℝ) : Continuous (test v c) := by
  unfold test
  fun_prop

theorem ordinate (B : Frame) {c : ℝ} {z : Space} (hw : z.2 ≠ 0)
    (h : test B.v c z = 0) : B.y (affine z) = c := by
  unfold test at h
  unfold Frame.y FourCycles.wedge affine
  dsimp only
  field_simp
  linarith

theorem no_three {f : Coeff} {z : ℝ → Space} {T : ℝ} (hz : ClosedOrbit f z T)
    {v : Plane} (hv : v ≠ 0) (hv' : ang f v = 0)
    {a b d c : ℝ} (hab : a < b) (hbd : b < d) (hd : d-a < T)
    (ha' : test v c (z a) = 0) (hb' : test v c (z b) = 0) (hd' : test v c (z d) = 0) :
    False := by
  obtain ⟨B,rfl⟩ := Frame.exists_frame v hv
  have hv' : (field f).T B.v = 0 := (field_T f _).trans hv'
  obtain ⟨y,hy,hm,⟨t,ht,hp⟩,he⟩ := hz.projects
  let L : Loop (field f) := ⟨y,hy,hm,t,ht,hp⟩
  have mem (s : ℝ) : affine (z s) ∈ range L.z := by rw [show range L.z = _ from he]; exact ⟨s,rfl⟩
  have a' := ordinate B (hz.interior a).ne' ha'
  have b' := ordinate B (hz.interior b).ne' hb'
  have d' := ordinate B (hz.interior d).ne' hd'
  have diff (r s : ℝ) (hr : r < s) (hs : s-r<T) : affine (z r) ≠ affine (z s) := by
    intro eq
    have hh := congrArg Lift.up eq
    rw [Lift.up_affine (hz.mem r) (hz.interior r),Lift.up_affine (hz.mem s) (hz.interior s)] at hh
    exact hz.distinct hr hs hh
  rcases same_level B L hv' (mem a) (mem b) (mem d) (a'.trans b'.symm)
      (a'.trans d'.symm) with h|h|h
  · exact diff a b hab (by linarith) h
  · exact diff a d (hab.trans hbd) hd h
  · exact diff b d hbd (by linarith) h

def crosses (g : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  g a < 0 ∧ 0 < g b ∧ g c < 0 ∧ 0 < g d

theorem excludes {f : Coeff} {z : ℝ → Space} {T : ℝ} (hz : ClosedOrbit f z T)
    {v : Plane} (hv : v ≠ 0) (hv' : ang f v = 0) (k : ℝ)
    {a b c d : ℝ} (ha : a < b) (hb : b < c) (hc : c < d) (ht : d-a<T) :
    ¬ crosses (test v k ∘ z) a b c d := by
  rintro ⟨ha',hb',hc',hd'⟩
  have h := (test_cont v k).comp hz.toTrajectory.cont
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Ioo ha.le h.continuousOn ⟨ha',hb'⟩
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo' hb.le h.continuousOn ⟨hc',hb'⟩
  obtain ⟨t,hh,hh'⟩ := intermediate_value_Ioo hc.le h.continuousOn ⟨hc',hd'⟩
  exact no_three hz hv hv' (hr.2.trans hs.1) (hs.2.trans hh.1)
    (by linarith [hh.2,hr.1]) hr' hs' hh'

end Oscillation
end Chambers
