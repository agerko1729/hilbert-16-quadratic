import TestedLine261
import SecMove261

/-! Near any horizontally aligned weak field, the regular
source side selects just one chamber as soon as the
generic chart is sufficient for regularity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f g k : Coeff} {B : Set Coeff}

theorem horizontal_code (h : f 9=0) : code 1 f=(-f 5)^15*key f := by
  have h₁ : firstV 1 f=(-f 5)^3 • (f 3,f 9) := by
    ext <;> simp [firstV,rawV,align,edge,hom,act,h]
    ring
  have h₂ : lastV 1 f=(-f 5)^3 • (f 5,f 11) := by
    ext <;> simp [lastV,rawV,align,edge,hom,act,h,perp] <;> ring
  have h₃ : midV 1 f=(-f 5)^3 • (f 4,f 10) := by
    rw [midV,h₁,h₂]
    ext <;> simp [rawV,align,edge,hom,act,h,perp] <;> ring
  unfold code key
  rw [h₁,h₂,h₃]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Tested.code (h : Tested f) (hn : f 9=0) (hk : key f≠0) : Elliptic.code 1 f≠0 := by
  have he : f 5 ≠ 0 := by
    intro e
    have ht : 0≤delta f := by simp [delta,Binary.delta,e,hn];positivity
    exact (delta_negative h.inf h.unique).not_ge ht
  rw [horizontal_code hn]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr he)) hk

theorem join_horizontal (hb : Convex ℝ B) (ho : IsOpen B) (hh : ∀ g∈B, g∈Hopf.plus → Tested g)
    (hf : f ∈ B) (hp : f∈Hopf.plus) (hu : f∈U) (hf' : f 9=0)
    (hg : g ∈ B) (hq : g∈Hopf.plus) (hg' : g 9=0) (hkey : key g≠0) : JoinedIn U f g := by
  have hgood := hh _ hg hq
  have he : code 1 (line f g 1)≠0 := by rw [line_one];exact hgood.code hg' hkey
  obtain ⟨k,hk,hr,hl,hj,ht⟩ := avoid_line hb ho hh hf hp hg hq (hgood.horizontal hg' hkey)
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
  apply hh'.horizontal hn
  intro hh
  exact he (by rw [←code_same hraw,horizontal_code hn,hh,mul_zero])

theorem Traced.horizontal (h : Traced k) (hz : vel k 0=0) (ht : tr k 0=0) (hn : k 9=0) :
    ∃ f, ∀ᶠ g in 𝓝 k, g 9=0 → g∈Hopf.plus → g∈U → JoinedIn U f g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have he := (Wheel.bias_limit k 1).eventually (Metric.ball_mem_nhds k hr)
  simp only [one_mul] at he
  obtain ⟨d,hd,hp⟩ := (eventually_mem_nhdsWithin.and he).exists
  let g := Wheel.bias k d
  have hg : g∈Hopf.plus := by
    refine ⟨by simp [g,Wheel.bias_vel,hz],?_⟩
    rw [show g=Wheel.bias k d from rfl,Wheel.bias_tr,ht,zero_add];exact mul_pos two_pos hd
  have hn' : g 9=0 := by simp [g,Wheel.bias,hn]
  have hc : Tendsto (Wheel.tilt g) (𝓝 0) (𝓝 g) := by
    simpa only [Wheel.tilt_base] using (Wheel.tilt_cont g).tendsto 0
  obtain ⟨v,hv,hh⟩ := ((horizontal_tilt hn' (hs hp hg).inf).and_eventually
    (hc.eventually (Metric.isOpen_ball.eventually_mem hp))).exists
  have hy : Wheel.tilt g v∈Hopf.plus := ⟨by simp [Wheel.tilt_vel,hg.1],by rw [Wheel.tilt_trace];exact hg.2⟩
  refine ⟨Wheel.tilt g v,?_⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with y h₁ h₂ h₃ h₄
  exact (join_horizontal (convex_ball k r) Metric.isOpen_ball (fun _ h => hs h)
    h₁ h₃ h₄ h₂ hh hy (by simp [Wheel.tilt,hn']) hv).symm

end Chambers.Node.Elliptic
