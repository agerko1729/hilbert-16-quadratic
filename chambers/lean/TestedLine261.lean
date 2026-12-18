import WeakSingle261

/-! The regular part of a half-neighborhood tested by
the rectangular chart. A finite number of leading
exceptions along a line can all be cleared simultaneously
by moving only the linear terms of one endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f g k : Coeff} {B : Set Coeff} {t : ℝ}

structure Tested (f : Coeff) : Prop where
  finite : ¬badFinite f
  inf : ¬badInfinity f
  nodal : leadingTag f=0
  unique : angularTag f=1
  nocircuit : ¬circuit f
  assess : Usable f → f∈U

def Traced (f : Coeff) := ∀ᶠ g in 𝓝 f, g∈Hopf.plus → Tested g

theorem Tested.horizontal (h : Tested f) (hn : f 9=0) (hk : key f≠0) : f∈U := by
  apply h.assess
  obtain ⟨A,u,g,hd,hg,hrect,hq,hh,h₁⟩ := shear_key hn hk
  obtain ⟨hl,ha⟩ := direct_tags hg h.inf hd
  obtain ⟨hr,hs⟩ := degree_zero hrect (fun he => h.inf (hg.inverse.infinity he))
    (hl.symm.trans h.nodal) (ha.symm.trans h.unique)
  exact ⟨_,_,_,hd,hg,hrect,hr,hs,hq,hh,h₁⟩

theorem Tested.push {A : Matrix2} {u : Plane} (h : Tested f) (hg : Pushes A u f g)
    (hd : 0<determinant A) : Tested g := by
  obtain ⟨hl,ha⟩ := direct_tags hg h.inf hd
  exact ⟨fun h' => h.finite (hg.inverse.finite h'),fun h' => h.inf (hg.inverse.infinity h'),
    hl.symm.trans h.nodal,ha.symm.trans h.unique,fun h' => h.nocircuit (hg.inverse.orbital.carry_circuit h'),
    fun h' => hg.regular.mpr (h.assess (h'.pull hg hd))⟩

theorem plus_push {A : Matrix2} (h : f∈Hopf.plus) (hg : Pushes A 0 f g) : g∈Hopf.plus := by
  have h₁ := hg.forward 0
  have h₂ := (hg.eigenvalues 0).1
  simp only [h.1,act_zero,add_zero] at h₁ h₂
  exact ⟨h₁,h₂.symm ▸ h.2⟩

theorem Traced.push {A : Matrix2} (h : Traced f) (hd : 0<determinant A) : Traced (change A 0 f) := by
  have hm := det_inv_pos hd
  have hv : Continuous (change (inv A) 0) := continuous_iff_continuousAt.mpr
    (fun _ => change_contAt continuousAt_const continuousAt_const continuousAt_id hm.ne')
  have he : Tendsto (change (inv A) 0) (𝓝 (change A 0 f)) (𝓝 f) := by
    simpa only [linear_reverse hd.ne'] using hv.tendsto (change A 0 f)
  filter_upwards [he.eventually h] with g hh hg
  have hp := change_spec (inv A) 0 g hm.ne'
  exact (hh (plus_push hg hp)).push hp.inverse (det_inv_pos hm)

theorem line_in (hb : Convex ℝ B) (hf : f∈B) (hg : g∈B) (ht : t∈Icc (0:ℝ) 1) :
    line f g t ∈ B := hb hf hg (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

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

end Chambers.Node.Elliptic
