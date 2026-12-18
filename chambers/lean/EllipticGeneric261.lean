import EllipticFinite261
import EllipticAvoid261
import EllipticChart261

/-! Preserve the complex angular factor and use a small
perturbation to make the real-direction chart usable all
along the strong turn, except at already regular fields. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f g : Coeff} {a b : ℝ}

def testField (a b : ℝ) : Coeff := ![0,0,0,a,1,-1,0,0,0,0,2*a,1+b]

theorem test_factor (a b : ℝ) : Factored (testField a b) a b := by
  refine ⟨0,1,?_⟩
  intro p
  simp [testField,ang,hom,Q]
  ring

theorem test_code (h : b^2<4*a) : code a (testField a b)≠0 := by
  have he : edge a (testField a b)=(1,0) := by simp [edge,testField]
  have ha : 0<a := by linarith only [h,sq_nonneg b]
  have hf : align (edge a (testField a b))=Id2 := by rw [he];simp [align,Id2]
  have hv : Pushes (align (edge a (testField a b))) 0 (testField a b) (testField a b) := by
    rw [hf]
    simpa [change_id] using (change_spec Id2 0 (testField a b) id_pos.ne')
  rw [extracts hv,he]
  simp [key,testField,Affine.sq,ha.ne']
  exact (by positivity : 0<2*a+a).ne'

theorem Launch.starting (h : Launch a b f) :
    ∃ g, Launch a b g ∧ JoinedIn U f g ∧ code a g≠0 := by
  let k := testField a b
  let L := line f k
  have hc : Continuous L := by unfold L line;fun_prop
  have hl : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 f) := by
    have he : L 0=f := line_zero _ _
    rw [←he];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hv : code a (line f k 1)≠0 := by rw [line_one];exact test_code h.definite
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), code a (L t)≠0 := by
    have hs := ((finite_line hv).sdiff (t:={0})).isClosed.isOpen_compl
    have he : ∀ᶠ t in 𝓝 (0:ℝ), t ∉ {t | code a (line f k t)=0} \ {0} := hs.mem_nhds (by simp)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hn he
    exact ht ⟨he,hn⟩
  obtain ⟨t,ht,hg,hj⟩ := (ht.and (hl.eventually (h.near.and (Duet.Hyper.near_join h.regular)))).exists
  have hz : vel (L t) 0=0 := by
    unfold L vel
    rw [line_hom,show hom f 0 1=0 from h.rotor.base];simp [k,testField,hom]
  exact ⟨_,hg hz (line_factor h.factor (test_factor _ _) _),hj,ht⟩

def Clean (a b : ℝ) (f : Coeff) :=
  ∀ t ∈ Ioc 0 (reachTime a b f), F a b f t ∈ U ∨ code a (F a b f t)≠0

theorem Launch.generic (h : Launch a b f) :
    ∃ g, Launch a b g ∧ JoinedIn U f g ∧ Clean a b g := by
  obtain ⟨k,hk,hj,hv⟩ := h.starting
  obtain ⟨g,hg,hs,hgj,hu⟩ := hk.avoid (finite_turn hv b)
  refine ⟨g,hg,hj.trans hgj,?_⟩
  intro t ht
  by_cases hn : code a (F a b g t)=0
  swap;exact .inr hn
  have he : code a (F a b k t)=0 := (code_same (same_left hs (M a b t))).symm.trans hn
  have hv : 0 ≤ tr (F a b g t) 0 := by
    rw [hg.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) hg.falls.le
  exact .inl ((hu _ he ht.1).resolve_left hv.not_gt)

end Chambers.Node.Elliptic
