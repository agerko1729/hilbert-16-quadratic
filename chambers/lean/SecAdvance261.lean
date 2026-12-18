import SecWeak261

/-! A one-sided comparison transfers cleanliness of a weak
attractor even when the comparison has isolated tangencies.
The strict inequalities are recovered by radial detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K H : Set Plane} {d : ℝ}

structure Advance (f g : Coeff) : Prop where
  wedge : ∀ p, 0≤Affine.wedge (vel f p) (vel g p)
  zero : ∀ p, vel g p=0 → vel f p=0

theorem Advance.exits (h : Advance f g) (hg : Guard g K) (hd : 0<d) : Exits (bias f d) g K := by
  intro p hp
  rcases hg.moving hp with hs|hs
  · left;rw [biased_wedge]
    exact add_pos_of_nonneg_of_pos (h.wedge _) (mul_pos hd hs)
  right;exact ⟨hs,d,hd,by rw [bias_vel,h.zero _ hs,zero_add]⟩

theorem Advance.push (h : Advance f g) (hg : Guard g K) (hd : 0<d) : RadialPush (bias f d) K := by
  intro p hp hn s hv
  by_cases hz : vel g p=0
  · rw [bias_vel,h.zero _ hz,zero_add] at hv
    exact (smul_left_injective ℝ hn hv) ▸ hd
  have hs : 0<spin g p := by
    rcases hg.closure_cases hp with hp|hp
    · exact hg.positive hp hn
    exact (hg.moving hp).resolve_right hz
  have hw : 0<Affine.wedge (vel (bias f d) p) (vel g p) := by
    rw [biased_wedge];exact add_pos_of_nonneg_of_pos (h.wedge _) (mul_pos hd hs)
  rw [hv,wedge_scale₁] at hw
  exact pos_of_mul_pos_left hw hs.le

theorem Advance.two (h : Advance f g) (hg : Guard g K) (hd : 0<d)
    (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H) (hs : H ⊆ inner K)
    (hr : Rotor f) (ht : 0<tr (bias f d) 0) (hv : 0<det (bias f d) 0) (hl : (zeros (bias f d)).Finite) :
    ¬noPair (bias f d) := by
  have hi : Out (bias f (2*d)) (bias f d) H := by
    intro p _
    refine ⟨d,hd,?_⟩
    rw [bias_vel,bias_vel,add_assoc,←add_smul,two_mul]
  have hs' := hr.biased d
  have hu := hi.enters hf he
  obtain ⟨G,hG,hG',ha⟩ := hf.pull_orbit hs' hu (hi.pull hf he) ht hv hl
  obtain ⟨r,_,hp⟩ := hf.point (show ((1,0):Plane)≠0 by simp)
  have hx : 0 < spin (bias f d) (r • (1,0)) := by
    rw [bias_spin,←bias_spin f (2*d)]
    exact (hf.moving hp).resolve_right (he _ hp)
  obtain ⟨J,hJ,hJ',hb⟩ := hg.push_orbit hs' hf (h.exits hg hd) (h.push hg hd) hu hl
    (hs hp.1) (fun h => inner_ne h hp.1) hx
  intro hn
  have hq := hn ⟨hG,ha⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

theorem Advance.clean (h : Advance f g) (hg : Node.Elliptic.Weak g)
    (hf : Hopf.Clean f 0) (ha : Hopf.first f 0<0) (hr : Rotor f) : Hopf.Clean g 0 := by
  apply hg.clean_of_no_guard
  intro K hK
  have hl := nearby (leading_of_good_infinity hf.infinite) hf.simple hf.positive
  have he := hf.near (Hopf.cubic hf.zero hf.trace hf.positive ha.ne)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d) := by
    have ht := ((bias_limit f 1).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
    simp only [one_mul] at ht
    filter_upwards [ht,self_mem_nhdsWithin] with d hh hd
    have hs : 0<tr (bias f d) 0 := by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd
    obtain ⟨hu,hv⟩ := (hh (hr.biased d).base).2 (mul_neg_of_pos_of_neg hs ha)
    exact (noPair_near hu (hr.biased d).base (le_of_eq (congrArg Prod.snd hv))).self_of_nhds (hr.biased d).base
  have hv := weak_birth hf.zero hf.trace hf.positive (t:=2) (by linarith only [ha])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  obtain ⟨d,hd,hn,⟨hs,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and (hm.and (((bias_limit f 1).eventually hl).and
      (((bias_limit f 2).eventually hl).and hv)))).exists
  rw [one_mul] at hs he
  exact h.two hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd) he hs hn

end Chambers.Wheel

namespace Chambers.SecWeak
open Chambers.Affine
variable {a b h d c : ℝ}

theorem Gap.turn (hg : Gap a b h) (hd : d≤c) : Wheel.Advance (S a b h d) (S a b h c) := by
  constructor
  · intro p
    rw [show wedge (vel (S a b h d) p) (vel (S a b h c) p)=(c-d)*p.2^2*D a b h p by
      simp [S,vel,hom,wedge,D];ring]
    by_cases hp : p=0
    · simp [hp]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)) (hg.pos hp).le
  intro p hp
  by_cases hn : p=0
  · rw [hn];exact (origin ..).1
  rw [hg.solve hn hp];exact (other ..).1

end Chambers.SecWeak
