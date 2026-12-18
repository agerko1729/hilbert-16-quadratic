import SctKey261

/-! A general local gluing criterion. Only horizontal
    centered source perturbations off the exceptional
    polynomial need to be tested for neutral cycles. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bridge
open Node.Elliptic (Often line line_in line_one line_zero line_hom same_lead code code_same finite_line horizontal_code key plus_push horizontal_tilt Active Related)
open Chambers.Affine
variable {f g k : Coeff} {B : Set Coeff} {t : ℝ}

structure Safe (f : Coeff) : Prop where
  finite : ¬badFinite f
  inf : ¬badInfinity f
  nocircuit : ¬circuit f
def Clear (f : Coeff) := ∀ᶠ g in 𝓝 f, g∈Hopf.plus → Safe g
def Condition (g : Coeff) := g 9=0 → g 5≠0 ∧ (g∈Hopf.plus → dual g≠0 → g∈U)

theorem line_often (hf : f∈Hopf.plus) (hg : g∈Hopf.plus)
    (ht : t∈Ioc (0:ℝ) 1) (he : Safe (line f g t)) :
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

theorem avoid_line (hb : Convex ℝ B) (ho : IsOpen B) (hh : ∀ g∈B, g∈Hopf.plus → Safe g)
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

theorem join_horizontal (hb : Convex ℝ B) (ho : IsOpen B) (hh : ∀ g∈B, g∈Hopf.plus → Safe g)
    (hface : ∀ g∈B, Condition g)
    (hf : f ∈ B) (hp : f∈Hopf.plus) (hu : f∈U) (hf' : f 9=0)
    (hg : g ∈ B) (hq : g∈Hopf.plus) (hg' : g 9=0) (hkey : dual g≠0) : JoinedIn U f g := by
  have he : dual (line f g 1)≠0 := by rwa [line_one]
  obtain ⟨k,hk,hr,hl,hj,ht⟩ := avoid_line hb ho hh hf hp hg hq ((hface g hg hg').2 hq hkey)
    ((dual_finite he).inter_of_left (Ioc 0 1)) inter_subset_right
  refine JoinedIn.trans (y:=k) ?_ hj.symm
  have hc : Continuous (line f k) := by unfold line;fun_prop
  apply JoinedIn.ofLine hc.continuousOn (line_zero _ _) (line_one _ _)
  rintro _ ⟨t,ht',rfl⟩
  rcases ht'.1.eq_or_lt with rfl|ht''
  · rw [line_zero];exact hu
  by_cases he : dual (line f g t)=0
  · exact ht _ ⟨he,ht'',ht'.2⟩
  have hraw : Unfold.same (line f k t) (line f g t) :=
    fun _ => by rw [line_hom,line_hom,hl]
  have hn : line f k t 9=0 := by
    rw [(same_lead hraw).2.2.2.1];simp [line,hf',hg']
  apply (hface _ (line_in hb hf hk ht') hn).2 (line_in Hopf.plus_convex hp hr ht')
  intro hh
  exact he (by rw [←dual_same hraw,hh])

theorem Clear.horizontal (h : Clear k) (hz : vel k 0=0) (ht : 0≤tr k 0) (hn : k 9=0) (he : ∀ᶠ g in 𝓝 k, Condition g) :
    ∃ f, ∀ᶠ g in 𝓝 k, g 9=0 → g∈Hopf.plus → g∈U → JoinedIn U f g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.and he)
  have he := (Wheel.bias_limit k 1).eventually (Metric.ball_mem_nhds k hr)
  simp only [one_mul] at he
  obtain ⟨d,hd,hp⟩ := (eventually_mem_nhdsWithin.and he).exists
  let g := Wheel.bias k d
  have hg : g∈Hopf.plus := by
    refine ⟨by simp [g,Wheel.bias_vel,hz],?_⟩
    rw [show g=Wheel.bias k d from rfl,Wheel.bias_tr];exact add_pos_of_nonneg_of_pos ht (mul_pos two_pos hd)
  have hn' : g 9=0 := by simp [g,Wheel.bias,hn]
  have hc : Tendsto (Wheel.tilt g) (𝓝 0) (𝓝 g) := by
    simpa only [Wheel.tilt_base] using (Wheel.tilt_cont g).tendsto 0
  obtain ⟨v,hv,hh⟩ := ((dual_tilt hn' ((hs hp).1 hg).inf ((hs hp).2 hn').1).and_eventually
    (hc.eventually (Metric.isOpen_ball.eventually_mem hp))).exists
  have hy : Wheel.tilt g v∈Hopf.plus := ⟨by simp [Wheel.tilt_vel,hg.1],by rw [Wheel.tilt_trace];exact hg.2⟩
  refine ⟨Wheel.tilt g v,?_⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with y h₁ h₂ h₃ h₄
  exact (join_horizontal (convex_ball k r) Metric.isOpen_ball (fun _ h => (hs h).1) (fun _ h => (hs h).2)
    h₁ h₃ h₄ h₂ hh hy (by simp [Wheel.tilt,hn']) hv).symm

theorem Clear.active (h : Clear k) (hz : vel k 0=0) (ht : 0≤tr k 0) : Active k := by
  intro hn
  have hp : ∃ᶠ g in 𝓝 k, g∈Hopf.plus := by
    rcases ht.eq_or_lt with he|ht
    · exact Hopf.plus_frequent hz he.symm
    exact fun hn => hn.self_of_nhds ⟨hz,ht⟩
  obtain ⟨g,hg,hh,hv⟩ := (hp.and_eventually
    (h.and (eventually_eventually_nhds.mpr hn))).exists
  have he := hh hg
  have hc : Continuous (fun k => tr k 0) := by unfold tr;fun_prop
  obtain ⟨y,⟨hu,hz,_⟩,ht,hy⟩ := ((Unfold.centered he.finite he.inf he.nocircuit hg.1 hg.2.ne').and_eventually
    ((hc.continuousAt.eventually_const_lt hg.2).and hv)).exists
  exact hy ⟨⟨hz,ht⟩,hu⟩

end Chambers.Sct.Bridge
