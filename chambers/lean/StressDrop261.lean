import StressDerivative261
/-! Detune the source so that the saddle point on
a stationary rim moves strictly inwards. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress.Step
open Chambers.Affine Wheel
variable {s : Step} {z : Plane} {a c t : ℝ} {K : Set Plane} {R : SecPair.Base}
def strain (R : SecPair.Base) (t : ℝ) : Coeff := R.W+t • ![0,-1,0,0,0,0,0,0,2,0,0,0]
def tilt (z : Plane) : Plane := (-z.1,2*z.2)
theorem strain_vel (R : SecPair.Base) (t : ℝ) (z : Plane) :
    vel (strain R t) z=vel R.W z+t • tilt z := by
  ext <;> simp [vel,hom,strain,tilt] <;> ring
theorem strain_plus (ht : 0<t) : strain R t ∈ Hopf.plus := by
  constructor
  · rw [strain_vel,show vel R.W 0=0 from (SecWeak.origin ..).1];simp [tilt]
  simp [tr,strain,SecPair.Base.W,SecWeak.S];linarith only [ht]
theorem strain_lim (R : SecPair.Base) : Tendsto (strain R) (𝓝[>] 0) (𝓝 R.W) := by
  have hc : Continuous (strain R) := by unfold strain;fun_prop
  simpa only [strain,zero_smul,add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

def loss (s : Step) (z : Plane) :=
    s.N z*s.l (s.move z)*(3*s.N z-s.t*(s.X z*(-z.1)+s.Y z*(2*z.2))/(s.l z*s.N z))
theorem hot.loss_cont (h : s.hot a z) (ha : 0<a) : ContinuousAt s.loss z := by
  have hl := (h.pos ha).ne'
  have hn := mul_ne_zero hl h.2.1.ne'
  have hv := h.Ncont ha
  unfold loss move X Y E l Diff.m at *;fun_prop (disch:=assumption)

theorem hot.fall (h : s.hot a z) :
    s.push a c z (tilt z)=spin (Inject.boost s.P c) (s.bend a z)-z.2^2*s.loss z := by
  unfold push
  rw [h.agrees.eq_of_nhds]
  unfold spin wedge
  rw [Inject.component]
  simp [motion,tilt,loss,move,l,A,b,Inject.factor,SpinL.ht];ring

theorem Held.drops (k : s.Held a c K) (hR : s.matchAt R) :
    ∀ᶠt in 𝓝[>] (0:ℝ),∀z,s.bend a z∈rim K →
      tight (Inject.boost s.P c) (s.bend a z) (s.motion z (vel (strain R t) z)) := by
  have he : ∀ᶠt in 𝓝 (0:ℝ),∀z∈s.bend a ⁻¹' rim K,0<s.t*s.out z-t*s.loss z := by
    apply (k.good.proper k.low k.field.1.compact_rim).eventually_forall_of_forall_eventually
    intro p hp
    have hh:=(k.box (Guard.rim_closure hp)).2
    have hn : p≠0 := by intro hn;exact k.field.1.nonzero hp.1 (by rw [hn,s.bend0])
    have hc : ContinuousAt (fun v : ℝ×Plane=>s.t*s.out v.2-v.1*s.loss v.2) (0,p) :=
      (continuousAt_const.mul ((hh.out_cont k.low).comp (x:=((0:ℝ),p)) continuousAt_snd)).sub
        (continuousAt_fst.mul ((hh.loss_cont k.low).comp (x:=((0:ℝ),p)) continuousAt_snd))
    exact hc.eventually_const_lt (by simpa using mul_pos k.ahead (hh.2.2.2 hn))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht z hz
  have ho:=Guard.rim_closure hz
  have hh:=(k.box ho).2
  have hg : z.2^2*(s.t*s.out z-t*s.loss z)+t*spin (Inject.boost s.P c) (s.bend a z) ≤
      s.push a c z (vel (strain R t) z) := by
    rw [strain_vel,s.vector hR,push_add,hh.fall]
    linarith only [k.old ho]
  by_cases hy : z.2=0
  swap
  · exact .inl ((add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hy) (he z hz))
      (mul_nonneg ht.le (k.field.1.nonneg hz))).trans_le hg)
  rcases k.field.1.moving hz with hv|hv
  · exact .inl ((add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (he z hz).le) (mul_pos ht hv)).trans_le hg)
  have hpeg := (k.field.2 _ ho hv).resolve_left (k.field.1.nonzero hz.1)
  have hx : z.1=1:=congrArg Prod.fst hpeg
  right
  refine ⟨hv,-t,neg_neg_of_pos ht,?_⟩
  rw [strain_vel,s.vector hR,hpeg];simp [motion,w,q,tilt,hx,hy,Wheel.peg]

def floorTurn (s : Step) (z : Plane) (t : ℝ) :=
    -s.d'*z.1*s.u z-t*(s.u'*z.1+2*s.u z)
theorem Held.lower (k : s.Held a c K) (hd : s.d'<0) : ∀ᶠt in 𝓝[>] (0:ℝ),
    ∀z∈s.bend a ⁻¹' closure (inner K),0<(1-z.1)*(s.u z)^2+t*s.floorTurn z t := by
  have hw : ∀ᶠ t in 𝓝 (0:ℝ),∀z∈s.bend a ⁻¹' closure (inner K),
      0<(1-z.1)*(s.u z)^2+t*s.floorTurn z t ∨ 0<s.floorTurn z t := by
    apply (k.good.proper k.low k.field.1.compact_inner).eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨hx,h⟩:=k.box hp
    rcases hx.lt_or_eq with h₁|h₁
    · have hc : Continuous (fun v : ℝ×Plane=>(1-v.2.1)*(s.u v.2)^2+v.1*s.floorTurn v.2 v.1) := by
        unfold floorTurn u;fun_prop
      exact ((hc.tendsto (0,p)).eventually_const_lt (by simpa using mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos h.2.2.1))).mono fun _ h=>.inl h
    have hc : Continuous (fun v : ℝ×Plane=>s.floorTurn v.2 v.1) := by unfold floorTurn u;fun_prop
    exact ((hc.tendsto (0,p)).eventually_const_lt (by simpa [floorTurn,h₁] using mul_pos (neg_pos.mpr hd) h.2.2.1)).mono fun _ h=>.inr h
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hw ht p hp
  exact (hw p hp).elim id fun h=>add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (k.box hp).1) (sq_nonneg _)) (mul_pos ht h)

theorem horizontal (hR : s.matchAt R) (hu : 0<s.u z)
    (hk : 0<(1-z.1)*(s.u z)^2+t*s.floorTurn z t) (hn : z≠0) (hv : spin (strain R t) z≤0) :
    z.1≠0 ∧ (vel (strain R t) z).1≠0 := by
  have hh : vel (strain R t) z=(-z.2*s.u z-t*z.1,s.q z+2*t*z.2) := by
    rw [strain_vel,s.vector hR];ext <;> simp [w,tilt] <;> ring
  rw [spin,hh] at hv
  have hx : z.1≠0 := by
    intro he
    have hy : z.2≠0:=fun hr=>hn (Prod.ext he hr)
    simp only [wedge,he] at hv
    linarith only [hv,mul_pos (sq_pos_of_ne_zero hy) hu]
  refine ⟨hx,?_⟩
  rw [hh]
  intro he
  change -z.2*s.u z-t*z.1=0 at he
  rw [he] at hv
  have hv' : z.1*(s.q z+2*t*z.2)≤0 := by simpa [wedge] using hv
  have key : (s.u z)^2*(z.1*(s.q z+2*t*z.2))=z.1^2*((1-z.1)*(s.u z)^2+t*s.floorTurn z t) := by
    unfold q floorTurn
    linear_combination -z.1*(s.d'*z.1*s.u z+2*t*s.u z-s.u'*(s.u z*z.2-t*z.1))*he
  exact (mul_pos (sq_pos_of_ne_zero hx) hk).not_ge (key ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv')

theorem Held.springs (k : s.Held a c K) (hR : s.matchAt R) (hr : Lobe R) (hd : R.d<0) :
    ∀ᶠt in 𝓝[>] (0:ℝ),∃G,(Chambers.field (strain R t)).PeriodicOrbit G := by
  have hu:=strain_lim R
  have hrot : Rotor R.W := SecWeak.rotor ..
  filter_upwards [k.drops hR,k.lower (hR.2.2.1 ▸ hd),hu.eventually hrot.near,
    hu.eventually (Wheel.nearby (leading_of_good_infinity hr.inf) hr.simple hr.mark.det),
    self_mem_nhdsWithin] with t he hl hw hm ht
  have hp:=strain_plus (R:=R) ht
  obtain ⟨G,hg,_⟩:=trap k.field.1 (hw hp.1) hm.1 hm.2 hp.2 (s.bend_cont k.low) (s.bend0 a)
    (k.good.proper k.low k.field.1.compact_inner) (by
      intro p h
      obtain ⟨M,hM,hv⟩:=((k.box (Guard.rim_closure h)).2).derivative k.low
      exact ⟨M,hM,by rw [hv];exact he p h⟩)
    (fun p h=>horizontal hR (k.box h).2.2.2.1 (hl _ h))
  exact ⟨G,hg⟩
end Chambers.Fence.Crowd.Stress.Step
