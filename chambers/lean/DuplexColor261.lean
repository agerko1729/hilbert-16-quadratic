import DuplexSide261
import TwinFrame261
import ChartLabel261

/-! A sign invariant in the two-source degree-zero sector. Its
defining polynomial is symmetric in the two equilibria. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Color
open Chambers.Affine
open Zeros (sources)
variable {f g : Coeff} {p q u : Plane} {M : Matrix2} {a : Pair} {e : ℝ}

def mark (f : Coeff) (p q : Plane) := ang f (hom f (q-p) 0)

theorem trans (h : Pushes M u f g) :
    mark g (act M p+u) (act M q+u)=determinant M * mark f p q := by
  rw [mark,mark,add_sub_add_right_eq_sub,←act_sub,h.boundary,h.angular]

theorem flip (f : Coeff) (p q : Plane) : mark f q p = mark f p q := by
  unfold mark
  congr 1
  ext <;> simp [hom] <;> ring

theorem value (a : Pair) (e : ℝ) :
    mark (a.form e) (1,0) (-1,0) = -64*a.g*a.v^3*a.μ := by simp [mark,ang,hom,Pair.form];ring

theorem same (h : (sources f).ncard=2)
    (hp : p∈sources f) (hq : q∈sources f) (hn : p≠q)
    {x y : Plane} (hx : x∈sources f) (hy : y∈sources f) (hv : x≠y) :
    mark f x y=mark f p q := by
  have he : sources f={p,q} := by
    apply Eq.symm
    refine Set.eq_of_subset_of_ncard_le (pair_subset hp hq) ?_ ?_
    · rw [h,ncard_pair hn]
    exact finite_of_ncard_ne_zero (by omega)
  rw [he,mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (hv rfl).elim
  · rfl
  · exact flip _ _ _
  exact (hv rfl).elim

def candidate (f : Coeff) := leadingTag f=0 ∧ (sources f).ncard=2 ∧ (field f).cycles.Nonempty

theorem candidate.nozero (hc : candidate f) (hu : f∈U)
    (hp : p∈sources f) (hq : q∈sources f) (hn : p≠q) : mark f p q≠0 := by
  obtain ⟨a,e,hg,he,hj,M,u,hd⟩ := normalize_frame hu hc.2.1.ge
  have hf := hj.target_mem
  have hl := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hc.1
  have hw := a.good_degree hg (regular_of_mem hf) hl
  have hp' := source_push hp hd
  have hq' := source_push hq hd
  have hn' := hd.conjugacy.map.injective.ne hn
  have hg₁ : (sources (a.form e)).ncard=2 := by
    have h := counts_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp (mk_eq_of_joined hj.joined_subtype)) mem_connectedComponent
    exact (congrArg (fun z => z.2.1) h.symm).trans hc.2.1
  have hb (i : ℝ) (hi : i^2=1) : (i,0)∈sources (a.form e) :=
    ⟨a.root hi,a.regular_axis hg hi,a.source he hi⟩
  have hh := same hg₁ (hb 1 (by norm_num)) (hb (-1) (by norm_num)) (by norm_num) hp' hq' hn'
  obtain ⟨G,hG⟩ := hc.2.2
  have hm := hd.conjugacy.periodic hG.1
  obtain ⟨m,⟨hz,hi⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hm
  rw [field_eval] at hz
  rw [field_trace,field_det] at hi
  have hμ := Pair.nonzero_skew hg hw he ⟨hm,hs,hz⟩ (by linarith only [hi,sq_nonneg (tr (a.form e) m)])
  rw [trans hd,value] at hh
  exact right_ne_zero_of_mul (hh.trans_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg.1.ne')
    (pow_ne_zero _ hg.2.1.ne')) hμ))

theorem candidate_near (u : ↥U) : ∀ᶠ v in 𝓝 u,candidate v.val ↔ candidate u.val := by
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 leadingTag_locallyConstant u,
    (IsLocallyConstant.iff_eventually_eq _).1 counts_constant u,
    (IsLocallyConstant.iff_eventually_eq _).1 Capture.count_constant u] with v hl hs hc
  have hs := congrArg (fun z => z.2.1) hs
  change (sources v.val).ncard=(sources u.val).ncard at hs
  rw [sphere_count_eq (nonneutral v.2),sphere_count_eq (nonneutral u.2)] at hc
  unfold candidate
  rw [hl,hs,←encard_pos,←encard_pos,hc]
end Chambers.Twin.Color