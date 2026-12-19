import WheelRobust261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
def margin (g:Coeff) (c:ℝ) (p:Plane):=spin g p-c*Affine.sq p
def turn (g:Coeff) (c:ℝ) (p:Plane):=fderiv ℝ (spin g) p (vel g p)-c*fderiv ℝ Affine.sq p (vel g p)
def initialSpin (g:Coeff) (c:ℝ) (p:Plane) (t:ℝ):=wedge p (rayRate g p t)-c*Affine.sq p
theorem arc_turn (hd:HasDerivAt x (vel g (x t)) t) (c:ℝ):
    HasDerivAt (margin g c ∘ x) (turn g c (x t)) t:=by
  have h₁:Differentiable ℝ (spin g):=by unfold spin wedge vel hom;fun_prop
  have h₂:Differentiable ℝ Affine.sq:=by unfold Affine.sq;fun_prop
  exact ((h₁ _).hasFDerivAt.comp_hasDerivAt t hd).sub (((h₂ _).hasFDerivAt.comp_hasDerivAt t hd).const_mul c)
theorem contact (hr:Rotor g) (hh:RadialPull g K) (hx:p∈closure (inner K)) (hp:p≠0)
    (he:spin g p=0):0<turn g 0 p:=by
  obtain ⟨s,hs⟩:=Equator.proportional hp he
  simp only [turn,zero_mul,sub_zero,hs,hr.spin_turn _ _ he]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (hh _ hx hp _ hs) (hr.rot _ hp))
theorem turn_cont (g:Coeff):Continuous (fun z:ℝ×Plane=>turn g z.1 z.2):=by
  have h₁:ContDiff ℝ 1 (spin g):=by unfold spin wedge vel hom;fun_prop
  have h₂:ContDiff ℝ 1 Affine.sq:=by unfold Affine.sq;fun_prop
  have h₃:Continuous (vel g):=by unfold vel hom;fun_prop
  exact (((h₁.continuous_fderiv (by decide)).clm_apply h₃).comp continuous_snd).sub
    (continuous_fst.mul (((h₂.continuous_fderiv (by decide)).clm_apply h₃).comp continuous_snd))
theorem along (h:Rotor g) (c:ℝ):margin g c (t • p)=t^2*initialSpin g c p t:=by
  unfold margin spin initialSpin
  rw [velocity_rate h.base]
  simp [wedge,Affine.sq];ring
theorem ready (h:Guard f K) (hr:Rotor g) (hh:RadialPull g K):
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ p∈closure (inner K),p≠0 → margin g c p=0 → 0<turn g c p:=by
  have ha:∀ᶠ c in 𝓝 (0:ℝ),∀ z∈rim K ×ˢ Icc (0:ℝ) 1,
      initialSpin g c z.1 z.2=0 → 0<turn g c (z.2 • z.1):=by
    apply (h.compact_rim.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    by_cases he:initialSpin g 0 p t=0
    · have hn:=h.nonzero hp.1
      have ht':t≠0:=by
        intro hw
        apply (hr.rot _ hn).ne'
        simpa [initial,initialSpin,rayRate,hw] using he
      have hm:spin g (t • p)=0:=by simpa [margin,he] using along (p:=p) (t:=t) hr 0
      have hx:t • p∈closure (inner K):=by
        rcases ht.2.eq_or_lt with he|he
        · rw [show t=1 from he,one_smul];exact Guard.rim_closure hp
        exact subset_closure (rim_inner hp ⟨ht.1,he⟩)
      have hd:=contact hr hh hx (smul_ne_zero ht' hn) hm
      have hg:Continuous (fun u:ℝ×Plane×ℝ=>turn g u.1 (u.2.2 • u.2.1)):=
        (turn_cont g).comp (continuous_fst.prodMk (continuous_snd.snd.smul continuous_snd.fst))
      exact ((hg.continuousAt (x:=(0,p,t))).eventually_const_lt hd).mono fun _ hu _=>hu
    have hg:Continuous (fun u:ℝ×Plane×ℝ=>initialSpin g u.1 u.2.1 u.2.2):=by
      unfold initialSpin rayRate wedge act jac hom Affine.sq;fun_prop
    exact ((hg.continuousAt (x:=(0,p,t))).eventually_ne he).mono fun _ hu h=>(hu h).elim
  filter_upwards [ha] with c hh p hp hn he
  obtain ⟨v,hv,s,hs,rfl⟩:=h.chord hp hn
  rw [along hr] at he
  exact hh (v,s) ⟨hv,hs.1.le,hs.2⟩ ((mul_eq_zero.mp he).resolve_left (sq_pos_of_pos hs.1).ne')
end Chambers.Wheel.Wash