import SkiesJetLarge261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Compact
open Chambers.Affine Wheel Sct Sct.Cut
variable {P:Base} {K:Set Plane} {x:Plane} {e:ℝ}
def w (x:Plane):=2-x.1
def m (x:Plane):=x.2/w x
def phi (e:ℝ) (x:Plane):=w x*Real.exp (-m x/e)
theorem measured (hp:0<P.a) (h:Cut.cone P x) : 0<w x ∧ obey P (m x):=by
  obtain ⟨_,_,hl,hr,_⟩:=colors hp
  have hw:0<w x:=by unfold w;linarith only [h.weak hl hr]
  have hu (s:ℝ) (hs:x.1-s*x.2≤1): -1≤s*m x:=by
    unfold m;rw [←mul_div_assoc];apply (le_div_iff₀ hw).mpr;unfold w;linarith only [hs]
  exact ⟨hw,hu _ h.1,hu _ h.2⟩
theorem scaled (hw:0<w x) : w x ^2 • speed P (1/w x) (m x)=vel P.W x:=by
  ext <;> simp only [speed,hom,vel,m,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold w <;> ring
theorem moving (he:0<e) (hw:0<w x) {f:ℝ→Plane} (hf:f 0=x) (hd:HasDerivAt f (vel P.W x) 0)
    (hv:0<testR P e (1/w x) (m x)):¬IsLocalMax (fun t=>phi e (f t)) 0:=by
  have hu:HasDerivAt (fun t=>w (f t)) (-(vel P.W x).1) 0:=(show HasDerivAt (fun t=>(f t).1) (vel P.W x).1 0 from hd.fst).const_sub 2
  have hj:HasDerivAt (fun t=>(f t).2) (vel P.W x).2 0:=hd.snd
  have hm:=hj.div hu (hf.symm ▸ hw.ne')
  have hg:HasDerivAt (fun t=>phi e (f t))
      (Real.exp (-m x/e)/e*(w x)^2*testR P e (1/w x) (m x)) 0:=by
    apply (hu.mul (hm.neg.div_const e).exp).congr_deriv
    dsimp only [Pi.neg_apply,Pi.div_apply];rw [hf,←scaled (P:=P) hw]
    unfold testR m
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];field_simp;ring
  exact fun hx=>ne_of_gt (by positivity) (hx.hasDerivAt_eq_zero hg)
theorem bounds (h:Gap P):∃D:Set Plane,IsCompact D ∧
    ∀ᶠ Q in 𝓝 P,Sectorial Q → ∀K,Guard Q.W K → rim K⊆D:=by
  obtain ⟨M,e,a,hm,he,ha,hh⟩:=choice h
  let R:=1/a*Real.exp (M/e)/Real.exp (-M/e)
  let H:=fun z:Plane=>(2-z.1,z.1*z.2)
  refine ⟨H '' (Icc 0 R ×ˢ Icc (-M) M),(isCompact_Icc.prod isCompact_Icc).image (by unfold H;fun_prop),?_⟩
  filter_upwards [hh] with Q hh hQ K hk x hx
  have meas (p:Plane) (hp:p∈rim K):0<w p ∧ obey Q (m p):=measured hQ.pos (hQ.cone hk (Guard.rim_closure hp))
  have hc:ContinuousOn (phi e) (rim K):=by
    intro p hp;have hu:0<2-p.1:=(meas p hp).1
    apply ContinuousAt.continuousWithinAt
    unfold phi m w;fun_prop (disch:=positivity)
  obtain ⟨p,hp,hmax⟩:=hk.compact_rim.exists_isMaxOn ⟨x,hx⟩ hc
  obtain ⟨wp,hg⟩:=meas p hp
  obtain ⟨mg,mu⟩:=hh _ hg
  have hl:w p≤1/a:=by
    by_contra! hn
    have hz:1/w p<a:=(div_lt_iff₀ wp).mpr (by linarith only [(div_lt_iff₀ ha).mp hn])
    obtain ⟨f,hf,hd,hm⟩:=hk.tangent hp
    rw [hf] at hd
    apply moving he wp hf hd (mu _ ⟨by positivity,hz⟩)
    exact .of_forall (fun t=>by dsimp only;rw [hf];exact hmax (hm t))
  obtain ⟨wx,hy⟩:=meas x hx
  have mx:=(hh _ hy).1
  have hy':w x≤R:=by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    calc
      _≤phi e x:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg mx.2) he.le)) wx.le
      _≤phi e p:=hmax hx
      _≤_:=mul_le_mul hl (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [mg.1]) he.le))
        (Real.exp_pos _).le (by positivity)
  refine ⟨(w x,m x),⟨⟨wx.le,hy'⟩,mx⟩,?_⟩
  unfold H m;rw [mul_div_cancel₀ _ wx.ne'];ext <;>simp [w]
theorem confines (h:Gap P):∃B:Set Plane,IsCompact B ∧
    ∀ᶠ Q in 𝓝 P,Sectorial Q → ∀K,Guard Q.W K → closure (Wheel.inner K)⊆B:=by
  obtain ⟨D,hD,hd⟩:=bounds h
  let H:=fun w:ℝ×Plane=>w.1 • w.2
  refine ⟨insert 0 (H '' (Icc 0 1 ×ˢ D)),((isCompact_Icc.prod hD).image (show Continuous H by unfold H;fun_prop)).insert _,?_⟩
  filter_upwards [hd] with Q hh hq K hK p hp
  rcases eq_or_ne p 0 with rfl|hn
  · exact mem_insert _ _
  obtain ⟨q,hq',r,hr,rfl⟩:=hK.chord hp hn
  exact mem_insert_of_mem _ ⟨(r,q),⟨⟨hr.1.le,hr.2⟩,hh hq _ hK hq'⟩,rfl⟩
end Chambers.Skies.Median.Jet.Compact