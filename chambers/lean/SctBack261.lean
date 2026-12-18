import SctRatio261

/-! Local continuation in the open exclusion range of
    the signed sink. The sign of the trace here refers
    to reversed time, so the marked perturbations are
    centered sources. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole key plus_push)
open Wheel
variable {f g : Coeff} {A : Matrix2}

theorem Bridge.clear (hs : Sole f) (hi : ¬badInfinity f) (hc : ¬circuit f) : Bridge.Clear f := by
  filter_upwards [hs.near (leading_of_good_infinity hi),good_infinity_persists hi,
    Limit.simple_no_circuit hs.simple hi hc] with k hs hi hc hk
  have hs := hs hk.1
  exact ⟨(show Node.Source k 0 from ⟨hk.1,hs.2.1,hk.2,hs.2.2⟩).goodFinite,hi,hc⟩

theorem Bridge.align (hp : Pushes A 0 f g) (hd : 0<determinant A) (hn : g 9=0) (hi : ¬badInfinity g) :
    ∃ (B : Coeff → Matrix2) (H : Coeff → Coeff), Tendsto H (𝓝 f) (𝓝 g) ∧
      ∀ᶠ k in 𝓝 f, 0<determinant (B k) ∧ Pushes (B k) 0 k (H k) ∧ H k 9=0 := by
  have he : ang g (1,0)=0 := by simp [ang,hom,hn]
  have hr : (1,0)≠(0:Plane) := by simp
  obtain ⟨r,h₀,hr',hs⟩ := root_branch' (fun hn => hi ⟨_,hr,he,.inr hn⟩) hr he
  let M := fun k => rotate (r k)
  let K := fun k => change (M k) 0 k
  have hm : 0<determinant (M g) := rotate_pos (h₀.trans_ne hr)
  have hM : ContinuousAt M g := by unfold M rotate;fun_prop
  have hK : ContinuousAt K g := change_contAt hM continuousAt_const continuousAt_id hm.ne'
  have hs' : K g=g := by
    rw [show K g=change (M g) 0 g from rfl,show M g=Id2 by simp [M,rotate,h₀,Id2],change_id]
  have hu : Tendsto K (𝓝 g) (𝓝 g) := by simpa only [hs'] using hK.tendsto
  let L := change A 0
  have hc : Continuous L := change_cont continuous_const continuous_const continuous_id (fun _ => hd.ne')
  have ht : Tendsto L (𝓝 f) (𝓝 g) := (change_spec A 0 f hd.ne').unique hp ▸ hc.tendsto f
  refine ⟨fun k => compose (M (L k)) A,K ∘ L,hu.comp ht,?_⟩
  filter_upwards [ht.eventually hs] with k hs
  have hh := (change_spec A 0 k hd.ne').comp (change_spec (M (L k)) 0 (L k) (rotate_pos hs.1).ne')
  simp only [act_zero,add_zero] at hh
  exact ⟨by rw [det_comp];exact mul_pos (rotate_pos hs.1) hd,hh,rotate_spec hs.1 hs.2⟩

def Detect (g : Coeff) := g 9=0 → g 5≠0 ∧
  (Sole g → 0<tr g 0 → Bridge.dual g≠0 → ¬neutral g ∧ noPair g)

def Excludes (f : Coeff) := ∃ A g, 0<determinant A ∧ Pushes A 0 f g ∧ g 9=0 ∧ ∀ᶠ u in 𝓝 g, Detect u

def OpenShallow (f : Coeff) := ∀ᶠ g in 𝓝 f, Face g → shallow g

theorem OpenShallow.pull (h : OpenShallow g) (he : Face g) (hp : Pushes A 0 f g) (hd : 0<determinant A) :
    Excludes (reverse f) := by
  have hr : Tendsto reverse (𝓝 (reverse g)) (𝓝 g) := by
    simpa only [reverse_twice] using reverse_cont.tendsto (reverse g)
  refine ⟨reverseA A,reverse g,by rw [reverse_det];exact hd,reverse_push hp,
    by simp [reverse,reflect,he.level],?_⟩
  filter_upwards [hr.eventually (he.near.and h)] with k he hk
  have hh := he.1 (by simp [reverse,reflect,hk])
  have hw : k 5≠0 := by simpa [reverse,reflect] using hh.vertical
  refine ⟨hw,fun hs ht hk => ?_⟩
  obtain ⟨hn,hy⟩ := hh.thin (he.2 hh) (by rwa [reverse_dual,neg_ne_zero]) (sole_reverse hs)
    (by rw [reverse_tr];exact neg_neg_of_pos ht)
  exact ⟨reverse_avoids hn,by simpa only [reverse_twice] using reverse_thin hy⟩

theorem Excludes.localClass (hx : Excludes f) (hs : Sole f) (hi : ¬badInfinity f)
    (hc : ¬circuit f) (ht : 0≤tr f 0) : Sct.localClass f := by
  refine ⟨(Bridge.clear hs hi hc).active hs.1 ht,?_⟩
  obtain ⟨A,g,hd,hp,hn,hnear⟩ := hx
  have hg := sole_push hs hp
  have hi' : ¬badInfinity g := fun h => hi (hp.inverse.infinity h)
  have hc' : ¬circuit g := fun h => hc (hp.inverse.orbital.carry_circuit h)
  have ht' : 0≤tr g 0 := by simpa [act_zero] using ht.trans_eq (hp.eigenvalues 0).1.symm
  have hclear := Bridge.clear hg hi' hc'
  have he : ∀ᶠ u in 𝓝 g, Bridge.Condition u := by
    filter_upwards [hnear,hclear,hg.near (leading_of_good_infinity hi')] with k hv hh hs hn
    refine ⟨(hv hn).1,fun hp hk => (regular_iff _).mpr ?_⟩
    obtain ⟨hu,hi,hc⟩ := hh hp
    have ho := ((hv hn).2 (hs hp.1) hp.2 hk).1
    exact fun e => e.elim hu fun e => e.elim hi fun e => e.elim ho hc
  obtain ⟨x,hx⟩ := hclear.horizontal hg.1 ht' hn he
  obtain ⟨B,H,hH,hb⟩ := Bridge.align hp hd hn hi'
  refine ⟨x,?_⟩
  filter_upwards [hb,hH.eventually hx] with y he hx hy hu
  obtain ⟨hd,hp,hk⟩ := he
  exact (hx hk (plus_push hy hp) (hp.regular.mpr hu)).trans (hp.joined hd hu).symm

theorem Excludes.freq (hx : Excludes f) (hs : Sole f) (hi : ¬badInfinity f) (ht : 0<tr f 0) :
    ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt f v) := by
  obtain ⟨A,g,_,hp,hn,hnear⟩ := hx
  have hg := sole_push hs hp
  have hi' : ¬badInfinity g := fun h => hi (hp.inverse.infinity h)
  have ht' : 0<tr g 0 := by simpa [act_zero] using ht.trans_eq (hp.eigenvalues 0).1.symm
  have hG : Tendsto (tilt g) (𝓝 0) (𝓝 g) := by simpa only [tilt_base] using (tilt_cont g).tendsto 0
  have hA : Continuous (Node.Elliptic.trans A) := by unfold Node.Elliptic.trans Wheel.slope;fun_prop
  have hT : Tendsto (Node.Elliptic.trans A) (𝓝 0) (𝓝 0) := by
    simpa only [show Node.Elliptic.trans A 0=0 by simp [Node.Elliptic.trans,Wheel.slope]] using hA.tendsto (0:Plane)
  apply hT.frequently
  apply ((Bridge.dual_tilt hn hi' (hnear.self_of_nhds hn).1).and_eventually
    (hG.eventually (hnear.and (hg.near (leading_of_good_infinity hi'))))).mono
  rintro v ⟨hv,ha,hb⟩
  apply noPair_pull (Node.Elliptic.push_tilt hp v).conjugacy (by change act A 0+0=0;simp [act_zero])
  exact ((ha hn).2 (hb (by simp [tilt_vel,hg.1])) ((tilt_trace _ _).symm ▸ ht') hv).2

theorem Excludes.thin (hx : Excludes f) (hs : Sole f) (hi : ¬badInfinity f) (ht : 0≤tr f 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), LeadingRegular (bias f t) ∧ Sole (bias f t) ∧
      ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt (bias f t) v) := by
  obtain ⟨A,g,hd,hp,hn,hnear⟩ := hx
  have hv : Tendsto (bias f) (𝓝[>] (0:ℝ)) (𝓝 f) := by simpa only [one_mul] using bias_limit f 1
  have hu : Tendsto (bias g) (𝓝[>] (0:ℝ)) (𝓝 g) := by simpa only [one_mul] using bias_limit g 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (hs.near (leading_of_good_infinity hi)),
    hv.eventually (good_infinity_persists hi),hu.eventually (eventually_eventually_nhds.mpr hnear)]
    with t ht' hq hi he
  have hh := hq (by simp [bias_vel,hs.1])
  have hx : Excludes (bias f t) := ⟨A,_,hd,push_bias hp t,hn,he⟩
  exact ⟨leading_of_good_infinity hi,hh,hx.freq hh hi (by rw [bias_tr];exact add_pos_of_nonneg_of_pos ht (mul_pos two_pos ht'))⟩

end Chambers.Sct
