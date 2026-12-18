import SctSide261
import SctRes261
import SctCarryTrap261

/-! Two supporting lines confine the period disks even
    after a small perturbation. On those disks reducing
    the source trace on the resonant section is inward. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base.Resonant
open Chambers.Affine Wheel
open Node.Elliptic (Trap clockwise)
variable {P Q : Base} (h : P.Resonant) {S : Set Plane}
include h

theorem front (hn : peg 1∉S) : Side.avoids P.R S 1 0 := by
  intro p hp he hv hw
  have hx : p.1=1 := by unfold Side.ht at he;linarith only [he]
  have hy : p.2≠0 := fun e => hn ((show p=peg 1 from Prod.ext hx e) ▸ hp)
  have hw' : (vel P.R p).1=0 := by simpa [wedge] using hw
  simp only [spin,wedge,hw',mul_zero,sub_zero,hx,one_mul] at hv
  rw [vel,r_eval,hx] at hv
  linarith only [hv,mul_pos h.gap.bpos (sq_pos_of_ne_zero hy)]

theorem left : Side.avoids P.R S (1-P.a) (-P.e) := by
  intro p _ he _ hw
  have ht : 1=(1-P.a)*p.1+P.e*p.2 := by unfold Side.ht at he;linarith only [he]
  have hn : ((p.1-P.d*p.2,p.2):Plane)≠0 := by
    intro he
    have hv := congrArg Prod.fst he
    have hu : p.2=0 := congrArg Prod.snd he
    simp [hu] at hv ht
    simp [hv] at ht
  have hu : vel P.R p = (0,-SecWeak.D P.a P.b (P.a*P.d-P.e) (p.1-P.d*p.2,p.2)) := by
    unfold vel;conv_lhs => rw [ht]
    exact r_line ..
  rw [hu] at hw
  unfold wedge at hw
  linarith only [hw,mul_pos h.positive (h.gap.pos hn)]

theorem transfer (k : Q.Resonant) (hd : P.d≤Q.d) (ha : P.a=Q.a) (hb : P.b=Q.b)
    (he : P.e=Q.e) (ht : P.d<0) (hbnd : Trap P.R) : Trap Q.R := by
  obtain ⟨f,K,hg,he',hp⟩ := hbnd
  let S := closure (inner K)
  have hn : peg 1∉S := fun he => (by simp [peg] : peg 1≠0) (hp.sole he P.otherR.1)
  let L := mix P.R (leftPair Q.R clockwise)
  have hv : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 P.R) := by
    simpa [L,mix_zero] using ((mix_cont P.R (leftPair Q.R clockwise)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hs : ∀ᶠ g in 𝓝 P.R, 0<tr g 0 := by
    have hh : Continuous (fun f => tr f 0) := by unfold tr;fun_prop
    exact hh.continuousAt.eventually_const_lt ((neg_pos.mpr ht).trans_eq P.markR.2.1.symm)
  obtain ⟨t,ht,hr,hx,hy,hs,hf,he',hp⟩ := (eventually_mem_nhdsWithin.and (hv.eventually
    (h.rotor.near.and (((h.front hn).near hg.compact_inner).and ((h.left.near hg.compact_inner).and
    (hs.and ((nearby h.lead h.sole.simple h.sole.2.1).and ((he'.near hg).and (hp.near hg h.rotor))))))))).exists
  have hz : vel (L t) 0=0 := by simp [L,mix_vel,SaddleForm.vel_left,act_zero,P.markR.1,Q.markR.1]
  obtain ⟨G,hG,hsub,hm⟩ := hg.pull_orbit (hr hz) he' (hp hz) hs hf.2 hf.1
  have hguard := periodic_guard (hr hz) hf.2 hG hm
  have hreg := RegularRim.of_orbit hG
  have hn' := Side.nest hguard hsub
  have hx := hx.support one_ne_zero hguard hreg hn'
  have hy := hy.support (sub_ne_zero.mpr h.large.ne) hguard hreg hn'
  have strict (p : Plane) (hp : p∈closure (inner G)) (hne : p≠0) :
      0<wedge (vel (L t) p) (vel Q.R p) := by
    have hnq : vel Q.R p≠0 := fun e => hn (((k.all p e).resolve_left hne) ▸ hn' hp)
    have hv : wedge (vel P.R p) (vel Q.R p)=(Q.d-P.d)*p.2^2*(1-p.1)*Base.L P p := by
      simp [wedge,vel,r_eval,←ha,←hb,←he,Base.L];ring
    have top : 0<1-p.1 := by simpa [Side.ht] using hx _ hp
    have side : 0<Base.L P p := by simpa [Side.ht,Base.L,sub_eq_add_neg] using hy _ hp
    rw [show wedge (vel (L t) p) (vel Q.R p)=
      wedge (vel P.R p) (vel Q.R p)+t*Affine.sq (vel Q.R p) by
        simp [L,mix_vel,SaddleForm.vel_left,wedge,act,clockwise,Affine.sq];ring,hv]
    exact add_pos_of_nonneg_of_pos (by have:=sub_nonneg.mpr hd;positivity) (mul_pos ht (sq_pos hnq))
  refine ⟨L t,G,hguard,fun p hp => strict p (Guard.rim_closure hp) (hguard.nonzero hp.1),?_⟩
  intro p hp hn s hv
  have hr := hreg.strict hguard hp hn
  have hw := strict _ hp hn
  rw [hv,wedge_scale₂,wedge_flip] at hw
  exact neg_of_mul_pos_left hw (neg_nonpos.mpr hr.le)

end Chambers.Sct.Base.Resonant
