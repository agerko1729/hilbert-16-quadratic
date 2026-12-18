import SctTest261
import SctOpen261

/-! The regular part of a half-neighborhood tested by
the rectangular chart. A finite number of leading
exceptions along a line can all be cleared simultaneously
by moving only the linear terms of one endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Node.Elliptic (Often line line_in line_one line_zero line_hom same_lead code code_same finite_line horizontal_code key plus_push)
open Chambers.Affine
variable {f g k : Coeff} {B : Set Coeff} {t : ℝ}

structure Tested (f : Coeff) : Prop where
  finite : ¬badFinite f
  inf : ¬badInfinity f
  nocircuit : ¬circuit f
  assess : Generic f → f∈U

def Traced (f : Coeff) := ∀ᶠ g in 𝓝 f, g∈Hopf.plus → Tested g

theorem Tested.push {A : Matrix2} (h : Tested f) (hg : Pushes A 0 f g)
    (hd : 0<determinant A) : Tested g := by
  exact ⟨fun h' => h.finite (hg.inverse.finite h'),fun h' => h.inf (hg.inverse.infinity h'),
    fun h' => h.nocircuit (hg.inverse.orbital.carry_circuit h'),
    fun h' => hg.regular.mpr (h.assess (h'.pull hg hd))⟩

theorem Traced.push {A : Matrix2} (h : Traced f) (hd : 0<determinant A) : Traced (change A 0 f) := by
  have hm := det_inv_pos hd
  have hv : Continuous (change (inv A) 0) := continuous_iff_continuousAt.mpr
    (fun _ => change_contAt continuousAt_const continuousAt_const continuousAt_id hm.ne')
  have he : Tendsto (change (inv A) 0) (𝓝 (change A 0 f)) (𝓝 f) := by
    simpa only [linear_reverse hd.ne'] using hv.tendsto (change A 0 f)
  filter_upwards [he.eventually h] with g hh hg
  have hp := change_spec (inv A) 0 g hm.ne'
  have hi := hp.inverse
  simp only [act_zero,neg_zero] at hi
  exact (hh (plus_push hg hp)).push hi (det_inv_pos hm)

theorem line_often (hf : f∈Hopf.plus) (hg : g∈Hopf.plus)
    (ht : t∈Ioc (0:ℝ) 1) (he : Tested (line f g t)) :
    Often g (fun G => line f G t∈U) := by
  have hv := line_in Hopf.plus_convex hf hg ⟨ht.1.le,ht.2⟩
  let L := fun y : Coeff => g+t⁻¹ • (y-line f g t)
  have hc : Continuous L := by unfold L;fun_prop
  have h₀ : Tendsto L (𝓝 (line f g t)) (𝓝 g) := by simpa [L] using hc.tendsto (line f g t)
  have h' := Unfold.centered he.finite he.inf he.nocircuit hv.1 hv.2.ne'
  apply h₀.frequently
  apply h'.mono
  rintro y ⟨hy,hz,hs⟩
  have h₁ (p : Plane) (w : ℝ) :
      hom (L y) p w=hom g p w+t⁻¹ • (hom y p w-hom (line f g t) p w) := by
    ext <;> simp [L,hom] <;> ring
  have h₂ : vel (L y) 0=vel g 0+t⁻¹ • (vel y 0-vel (line f g t) 0) := h₁ 0 1
  have h₃ : line f (L y) t=y := by
    unfold L line
    rw [smul_add,smul_inv_smul₀ ht.1.ne']
    abel
  exact ⟨by simp [h₂,hg.1,hz,hv.1],fun p => by simp [h₁,hs p],by change line f (L y) t∈U; rw [h₃];exact hy⟩

theorem avoid_line (hb : Convex ℝ B) (ho : IsOpen B) (hh : ∀ g∈B, g∈Hopf.plus → Tested g)
    (hf : f ∈ B) (hp : f∈Hopf.plus) (hg : g ∈ B) (hq : g∈Hopf.plus) (hu : g∈U)
    {T : Set ℝ} (hT : T.Finite) (hs : T⊆Ioc 0 1) :
    ∃ k ∈ B, k∈Hopf.plus ∧ Unfold.same k g ∧ JoinedIn U g k ∧ ∀ t∈T, line f k t∈U := by
  induction T,hT using Set.Finite.induction_on with
  | empty => exact ⟨g,hg,hq,fun _ => rfl,JoinedIn.refl hu,by simp⟩
  | @insert t T _ hT ih =>
    obtain ⟨k,hk,hr,hl,hj,ha⟩ := ih ((subset_insert _ _).trans hs)
    have ht := hs (mem_insert t T)
    have he := hh _ (line_in hb hf hk ⟨ht.1.le,ht.2⟩) (line_in Hopf.plus_convex hp hr ⟨ht.1.le,ht.2⟩)
    have hm : ∀ᶠ G in 𝓝 k, ∀ t∈T, line f G t∈U := by
      apply hT.eventually_all.mpr
      intro s hS
      have hc : Continuous (fun G => line f G s) := by unfold line;fun_prop
      exact (hc.tendsto k).eventually (open_U.eventually_mem (ha _ hS))
    have hc : Continuous (fun G => tr G 0) := by unfold tr;fun_prop
    obtain ⟨y,⟨h₁,h₂,h₃⟩,h₄,h₅,h₆,h₇⟩ := ((line_often hp hr ht he).and_eventually
      ((ho.eventually_mem hk).and ((hc.continuousAt.eventually_const_lt hr.2).and
        ((Duet.Hyper.near_join hj.target_mem).and hm)))).exists
    refine ⟨y,h₄,⟨h₁,h₅⟩,fun p => (h₂ p).trans (hl p),hj.trans h₆,?_⟩
    rintro _ (rfl|h)
    · exact h₃
    exact h₇ _ h

theorem join_horizontal (hb : Convex ℝ B) (ho : IsOpen B) (hh : ∀ g∈B, g∈Hopf.plus → Tested g)
    (hface : ∀ g∈B, g 9=0 → Face g)
    (hf : f ∈ B) (hp : f∈Hopf.plus) (hu : f∈U) (hf' : f 9=0)
    (hg : g ∈ B) (hq : g∈Hopf.plus) (hg' : g 9=0) (hkey : key g≠0) : JoinedIn U f g := by
  have hgood := hh _ hg hq
  have he : code 1 (line f g 1)≠0 := by
    rw [line_one,horizontal_code hg']
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (hface g hg hg').vertical)) hkey
  obtain ⟨k,hk,hr,hl,hj,ht⟩ := avoid_line hb ho hh hf hp hg hq (hgood.assess ((hface g hg hg').generic hkey))
    ((finite_line he).inter_of_left (Ioc 0 1)) inter_subset_right
  refine JoinedIn.trans (y:=k) ?_ hj.symm
  have hc : Continuous (line f k) := by unfold line;fun_prop
  apply JoinedIn.ofLine hc.continuousOn (line_zero _ _) (line_one _ _)
  rintro _ ⟨t,ht',rfl⟩
  rcases ht'.1.eq_or_lt with rfl|ht''
  · rw [line_zero];exact hu
  by_cases he : code 1 (line f g t)=0
  · exact ht _ ⟨he,ht'',ht'.2⟩
  have hraw : Unfold.same (line f k t) (line f g t) :=
    fun _ => by rw [line_hom,line_hom,hl]
  have hn : line f k t 9=0 := by
    rw [(same_lead hraw).2.2.2.1];simp [line,hf',hg']
  have hh' := hh _ (line_in hb hf hk ht') (line_in Hopf.plus_convex hp hr ht')
  apply hh'.assess
  apply (hface _ (line_in hb hf hk ht') hn).generic
  intro hh
  exact he (by rw [←code_same hraw,horizontal_code hn,hh,mul_zero])

end Chambers.Sct
