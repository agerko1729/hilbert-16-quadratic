import StressDrop261
import StressMark261
import SpokeShear261
/-! Small shears make the comparison strict at both
horizontal crossings of an ordinary periodic orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress.Step
open Chambers.Affine Wheel
variable {s : Step} {z : Plane} {a c t : ℝ} {K : Set Plane} {R : SecPair.Base}

theorem Held.apart (k : s.Held a c K) (h : RegularRim (Inject.boost s.P c) K) :
    ∀p∈closure (inner K),p.1<1 := by
  obtain ⟨p,hp,hm,he⟩:=maximum k.field.1 0
  simp only [xi,zero_mul,sub_zero] at hm he
  obtain ⟨hx,hy⟩:=k.field.box k.base k.side k.reach p hp
  have ht : p.1<1 := by
    refine hx.lt_of_ne ?_
    intro ha
    rw [Inject.component] at he
    have hh : 0<Inject.factor s.P p := by
      rw [show Inject.factor s.P p=s.P.a+W₀ s.P*(1-p.1)+s.P.u*(1-xi s.P.r p) by
        unfold Inject.factor SpinL.ht W₀ xi;ring]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg k.base.peg
        (mul_nonneg k.base.wp.le (sub_nonneg.mpr hx))) (mul_nonneg k.base.up.le (sub_nonneg.mpr hy))
    have hb := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hh.ne')
    have hn : p≠0:=by intro hp;simp [hp] at ha
    exact spin_move (h.strict k.field.1 hp hn) (by simp [Inject.boost,vel,hom,ha,hb])
  exact fun _ hp=>(hm _ hp).trans_lt ht

def extra (f : Coeff) (t : ℝ) (z : Plane) := Spoke.diff f t z-((vel f (Spoke.slip t z)).2,0)
theorem side_vel (f : Coeff) (t : ℝ) (z : Plane) :
    vel (Spoke.swung (-t) f) z=vel f z+t • extra f t z := by
  have h:=Spoke.motion (-t) f (Spoke.slip t z)
  rw [Spoke.unslip] at h
  rw [h,extra,Spoke.change_vel]
  ext <;> simp [Spoke.slip]; ring
def strictPush (s : Step) (a c : ℝ) (K : Set Plane) (f : Coeff) :=
  ∀p∈s.bend a ⁻¹' rim K,0<s.push a c p (vel f p)
theorem Held.stable {f : Coeff} (k : s.Held a c K) (hf : s.strictPush a c K f) :
    ∀ᶠg in 𝓝 f,s.strictPush a c K g := by
  apply (k.good.proper k.low k.field.1.compact_rim).eventually_forall_of_forall_eventually
  intro p hp
  have h := (k.box (Guard.rim_closure hp)).2
  have hu : Continuous (fun z : Coeff×Plane=>vel z.1 z.2) := by unfold vel hom;fun_prop
  exact (hot.push_cont (v:=(f,p)) (c:=c) h k.low continuousAt_snd hu.continuousAt).eventually_const_lt (hf _ hp)
theorem Held.skews (k : s.Held a c K) (hR : s.matchAt R) (h : RegularRim (Inject.boost s.P c) K) :
    ∀ᶠt in 𝓝[>] (0:ℝ),s.strictPush a c K (Spoke.swung (-t) R.W) := by
  have he : ∀ᶠt in 𝓝 (0:ℝ),∀p∈s.bend a ⁻¹' rim K,
      0<s.push a c p (s.w p)+t*s.push a c p (extra R.W t p) ∨ 0<s.push a c p (extra R.W t p) := by
    apply (k.good.proper k.low k.field.1.compact_rim).eventually_forall_of_forall_eventually
    intro p hp
    have ho:=Guard.rim_closure hp
    have hh:=(k.box ho).2
    have hn : p≠0 := by intro hn;exact k.field.1.nonzero hp.1 (by rw [hn,s.bend0])
    have hc : Continuous (fun z : ℝ×Plane=>extra R.W z.1 z.2) := by
      unfold extra Spoke.diff Spoke.slip vel hom;fun_prop
    have hv:=hot.push_cont (c:=c) (v:=((0:ℝ),p)) hh k.low continuousAt_snd hc.continuousAt
    by_cases hy : p.2=0
    swap
    · have h₁ : 0<s.push a c p (s.w p) :=
        (mul_pos (mul_pos k.ahead (sq_pos_of_ne_zero hy)) (hh.2.2.2 hn)).trans_le (k.old ho)
      have hz : Continuous (fun z : ℝ×Plane=>s.w z.2) := by unfold w u q;fun_prop
      have hj := (hot.push_cont (c:=c) (v:=((0:ℝ),p)) hh k.low continuousAt_snd hz.continuousAt).add
        (continuousAt_fst.mul hv)
      exact (hj.eventually_const_lt (by simpa using h₁)).mono fun _ h=>.inl h
    have hx : p.1<1 := k.apart h (s.bend a p) ho
    have hx' : p.1≠0 := fun he=>hn (Prod.ext he hy)
    have hk : s.push a c p (extra R.W 0 p)=(p.1*(1-p.1))^2 := by
      unfold push extra
      rw [Spoke.slip_zero,s.vector hR]
      simp [wedge,vel,hom,Inject.boost,w,q,motion,bend,Spoke.diff,hy];ring
    have hv' : 0<s.push a c p (extra R.W 0 p) := hk.symm ▸ sq_pos_of_ne_zero (mul_ne_zero hx' (sub_pos.mpr hx).ne')
    exact (hv.eventually_const_lt hv').mono fun _ h=>.inr h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht p hp
  rw [side_vel,s.vector hR,push_add]
  rcases he p hp with h'|h'
  · exact h'
  have ho:=Guard.rim_closure hp
  have hn : p≠0 := by intro hn;exact k.field.1.nonzero hp.1 (by rw [hn,s.bend0])
  exact add_pos_of_nonneg_of_pos ((mul_nonneg (mul_nonneg k.ahead.le (sq_nonneg _))
    ((k.box ho).2.2.2.2 hn).le).trans (k.old ho)) (mul_pos ht h')

theorem Held.tested (k : s.Held a c K) (hR : s.matchAt R) (hr : Lobe R)
    (h : RegularRim (Inject.boost s.P c) K) :
    let S:=s.bend a ⁻¹' closure (inner K)
    test R.W S ∧ ∀r,test R.W (hull S r) := by
  have he (p q : Plane) (hq : s.bend a q∈closure (inner K)) (hx : p.1≤q.1) (hy : p.2=q.2) :
      p≠0 → spin R.W p≤0 → p.1≠0 ∧ (vel R.W p).1≠0 := by
    have ha : 0≤s.a' := by rw [←hR.1];linarith only [hr.radial,hr.up]
    have hu : s.u q≤s.u p := by unfold u;rw [hy];linarith only [mul_le_mul_of_nonneg_left hx ha]
    have hl:=((k.box hq).2.2.2.1).trans_le hu
    have hv:=mul_pos (sub_pos.mpr (hx.trans_lt (k.apart h (s.bend a q) hq))) (sq_pos_of_pos hl)
    simpa only [strain,zero_smul,add_zero] using horizontal (t:=0) hR hl (by simpa using hv)
  constructor
  · exact fun p hp=>he p p hp le_rfl rfl
  rintro r p ⟨⟨v,q⟩,⟨⟨_,hh⟩,hx,hy⟩,rfl⟩
  exact he _ _ hh hx hy

theorem Held.sustains (k : s.Held a c K) (hR : s.matchAt R) (hr : Lobe R)
    (h : RegularRim (Inject.boost s.P c) K) : Hatched R.W := by
  have hj:=k.good.proper k.low k.field.1.compact_inner
  obtain ⟨he,hf⟩:=k.tested hR hr h
  have hi:=leading_of_good_infinity hr.inf
  have hrot : Rotor R.W := SecWeak.rotor ..
  have hu : ∀ᶠg in 𝓝 R.W, g∈Hopf.plus → s.strictPush a c K g → Inject.Marked g := by
    filter_upwards [hrot.near,Wheel.nearby hi hr.simple hr.mark.det,he.near hj hrot,mark hj hi hrot hf] with g hg hd hy hm hp hv
    obtain ⟨G,hG,hs⟩:=trap k.field.1 (hg hp.1) hd.1 hd.2 hp.2 (s.bend_cont k.low) (s.bend0 a) hj (by
      intro p h
      obtain ⟨M,hM,hv'⟩:=((k.box (Guard.rim_closure h)).2).derivative k.low
      exact ⟨M,hM,by rw [hv'];exact .inl (hv p h)⟩) (hy hp.1)
    exact ⟨G,hG,hm hp.1 G hG hs⟩
  have ht : Tendsto (fun t:ℝ=>Spoke.swung (-t) R.W) (𝓝[>] 0) (𝓝 R.W) := by
    have hh := ((Spoke.continuous_swing R.W).comp continuous_neg).tendsto 0
    simpa only [Function.comp_def,neg_zero,Spoke.swing_zero] using hh.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,hp,hg⟩ := ((k.skews hR h).and (ht.eventually (eventually_eventually_nhds.mpr hu))).exists
  have h₁ : Hatched (Spoke.swung (-t) R.W) := by
    filter_upwards [hg,k.stable hp] with f hf hj hh
    exact hf hh hj
  have ha : 0<determinant (Spoke.matrix (-t)) := by simp
  have h₂ := h₁.direct (det_inv_pos ha)
  rwa [Spoke.swung,linear_reverse ha.ne'] at h₂
end Chambers.Fence.Crowd.Stress.Step
