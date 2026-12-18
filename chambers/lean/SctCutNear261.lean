import SctCutTrace261
import SctCutMean261

/-! Open control of the regular side of the two
    collision walls, with no clean-dynamics
    hypothesis on either wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable {P Q : Base} {r s t : ℝ} {f : Coeff}

def ready (P : Base) := 0<P.h ∧ P.d<P.h ∧ P.first<0 ∧
    ∀ Q : Base,Q.1=P.1 → Q.Loose → Hopf.Clean Q.W 0

theorem Large.near (h : Large P r) : ∀ᶠ T in 𝓝 P,ready T := by
  have hh : Continuous Base.h := by unfold Base.h;fun_prop
  have hd : Continuous Base.d := by unfold Base.d;fun_prop
  obtain ⟨e,w,hc⟩:=h.cert
  obtain ⟨hf,ht⟩:=h.negative
  exact (hh.continuousAt.eventually_const_lt (h.d.trans_lt ht)).and
    (((isOpen_lt hd hh).eventually_mem ht).and
    ((Base.cont_first.continuousAt.eventually_lt_const hf).and hc.clean))

def nudge (P : Base) (s t : ℝ) : Base := (((P.a,P.b),(P.h-s,P.d+t)),P.z)
def cutLift (P : Base) := RawBase.lift P.1
def Wall (P : Base) := 0<P.a ∧ P.h^2≤4*P.a*P.b ∧ P.cubic P.z=0 ∧ 0<P.z
theorem nudge_zero (P : Base) : nudge P 0 0=P := by simp [nudge,Base.a,Base.b,Base.d,Base.h,Base.z]
theorem cont_nudge : Continuous (fun w : Base × Plane=>nudge w.1 w.2.1 w.2.2) := by
  unfold nudge Base.a Base.b Base.d Base.h Base.z;fun_prop
theorem Large.wall (h : Large P r) (he : P.cubic P.z=0) (hz : 0<P.z) : Wall P := by
  refine ⟨h.a,?_,he,hz⟩
  rw [h.h,h.b];exact le_of_eq (by ring)

theorem Wall.pass (h : Wall P) (hs : 0≤s) (ht : 0<t) (ha : s=0 → P.h^2<4*P.a*P.b)
    (hv : ready (nudge P s t)) : (cutLift (nudge P s t)).Pure ∧ (cutLift (nudge P s t)).z<P.z := by
  let q:=nudge P s t
  have hk : SecWeak.Gap q.a q.b (-q.h) := by
    refine ⟨h.1,?_⟩
    change (-(P.h-s))^2<4*P.a*P.b
    rcases hs.eq_or_lt with rfl|hs
    · simpa using ha rfl
    have hh : 0<P.h-s := hv.1
    linarith only [h.2.1,mul_pos hs hh,pow_pos hs 2]
  have he : 0<RawBase.poly q.1 0 := by
    change 0<q.cubic 0
    simp only [Base.cubic]
    linarith only [show q.d<q.h from hv.2.1]
  have hu : RawBase.poly q.1 P.z<0 := by
    have he:=h.2.2.1
    unfold Base.cubic at he
    change P.z^3-(P.d+t)*P.z^2+(1+P.b-P.a)*P.z+(P.h-s-(P.d+t))<0
    linarith only [he,mul_pos ht (show 0<1+P.z^2 by positivity),hs]
  obtain ⟨u,hu,hk'⟩:=RawBase.descend h.2.2.2 he hu
  have hv' : (cutLift q).Valid := hk'.valid hu.1 hk
  exact ⟨⟨hv',hv.2.2.2 _ rfl hv'.loose,hv.2.2.1⟩,hk'.picked.trans_lt hu.2⟩

theorem Wall.pass_tail (h : Wall P) (hs : 0<s) (ht : 0<t)
    (hv : ready (nudge P s t)) (hd : P.d=0) (hc : (cutLift (nudge P s t)).Chosen f) :
    Base.negativeAccess f := by
  obtain ⟨ha,hz⟩:=h.pass hs.le ht (fun e=>(hs.ne' e).elim) hv
  apply ha.calm.lower_access ha.1.pos _ hc
  refine ⟨P.z,hz,?_⟩
  change P.z^3-0*P.z^2+(1+P.b-P.a)*P.z+(P.h-s-0)<0
  have he:=h.2.2.1;unfold Base.cubic at he;rw [hd] at he
  linarith only [he,hs]

theorem along {S : Set ℝ} {L : ℝ→Base} (hS : IsPreconnected S) (hL : ContinuousOn L S)
    (ht : ∀ u∈S, (cutLift (L u)).Pure) (hs : s∈S) (hr : r∈S)
    (hc : (cutLift (L s)).Chosen f) : (cutLift (L r)).Chosen f := by
  have hh : ContinuousOn (cutLift ∘ L) S := by
    intro u hu
    have hv : ContinuousAt RawBase.lift (L u).1 := (ht _ hu).1.root.contLift
    exact ((hv.comp continuousAt_fst).comp_continuousWithinAt (hL u hu))
  apply hc.wall (hS.image _ hh) _ (mem_image_of_mem _ hs) (mem_image_of_mem _ hr)
  rintro _ ⟨v,hv,rfl⟩;exact (ht _ hv).calm

theorem patch_ready (h : ∀ u∈Icc t r, 0<den s u ∧ Large (patch s u) u) :
    ∀ᶠ k in 𝓝 (0:ℝ),∀ u∈Icc t r,ready (nudge (patch s u) k k) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hc : ContinuousAt (fun v : Plane=>nudge (patch s v.2) v.1 v.1) (0,x) :=
    cont_nudge.continuousAt.comp (((patch_cont (h _ hx).1.ne').comp (f:=Prod.snd) (x:=((0:ℝ),x)) continuousAt_snd).prodMk
      (continuousAt_fst.prodMk continuousAt_fst))
  have hp := hc.tendsto
  rw [nudge_zero] at hp
  exact hp.eventually (h _ hx).2.near

theorem Large.cool (h : Large P r) (hc : P.cubic P.z=0) (hw : P.k=P.w) (hz : 0<P.z) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), (cutLift (nudge P k k)).Chosen f → Base.negativeAccess f := by
  obtain ⟨hd,he⟩:=patch_eq h.a h.b h.h hc hw
  obtain ⟨t,ht,hd,hx⟩:=next h.pos hz hd (show Large (patch P.z r) r from he.symm ▸ h)
  have hh (u) (hu : u∈Icc t r) : Wall (patch P.z u) :=
    (hx _ hu).2.wall (patch_value (hx _ hu).1.ne').1 hz
  filter_upwards [self_mem_nhdsWithin,(patch_ready hx).filter_mono nhdsWithin_le_nhds] with k hk hv hf
  change 0<k at hk
  let L:= fun u=>nudge (patch P.z u) k k
  have hL : ContinuousOn L (Icc t r) := by
    intro u hu
    exact (cont_nudge.continuousAt.comp ((patch_cont (hx _ hu).1.ne').prodMk
      (continuousAt_const (y:=(k,k))))).continuousWithinAt
  have hp (u) (hu : u∈Icc t r) := ((hh u hu).pass hk.le hk (fun e=>(hk.ne' e).elim) (hv _ hu)).1
  have h₁ : (cutLift (L r)).Chosen f := by unfold L;rw [he];exact hf
  exact (hh _ (left_mem_Icc.mpr ht)).pass_tail hk hk (hv _ (left_mem_Icc.mpr ht)) hd
    (along (L:=L) isPreconnected_Icc hL hp (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht) h₁)

end Chambers.Sct.Cut