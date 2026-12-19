import CorkHead261
import LagoonDusk261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
def IsolatedF (f:Coeff):=∀ p,vel f p=0 → p≠0 → 4*det f p<tr f p^2
theorem IsolatedF.uniform (h:IsolatedF f) (hl:LeadingRegular f) (hs:SimpleZeros f) (hz:vel f 0=0):Uniform f:=by
  obtain ⟨b,hb,hbij⟩:=Zeros.exists_bijections hl hs
  have hh:∀ᶠ g in 𝓝 f,∀p∈zeros f,p≠0→4*det g (b p g)<tr g (b p g)^2:=by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    by_cases he:p=0
    · exact Eventually.of_forall fun _ hn=>(hn he).elim
    have hc:Continuous (fun w:Coeff×Plane=>tr w.1 w.2^2-4*det w.1 w.2):=by unfold det tr;fun_prop
    have ht:Tendsto (fun g=>(g,b p g)) (𝓝 f) (𝓝 (f,p)):=by
      simpa only [id_eq,(hb p hp).start] using (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    exact (ht.eventually (hc.continuousAt.eventually_const_lt (sub_pos.mpr (h _ hp he)))).mono fun _ h _=>sub_pos.mp h
  have ht:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  filter_upwards [hh,hbij,(ht.tendsto f).eventually (hb 0 hz).unique] with g hh he hj hz p hp
  obtain ⟨q,hq,rfl⟩:=he.2.2 hp.zero
  rcases eq_or_ne q 0 with rfl|hn
  · exact hj hz
  exact ((Fence.Crowd.focal hp).not_gt (hh _ hq hn)).elim
end Lagoon
namespace Sheet.Bow
def rail (t:ℝ):Coeff:=![0,t,-t^2-(8/5-t)*(5/2-t)/4,1/2,5*t/4-41/20,1,0,1,-t,0,1,0]
def pole:=rail 0
theorem monic:vel pole 0=0 ∧ tr pole 0=0 ∧ det pole 0=1:=by simp [pole,rail,vel,hom,tr,det];norm_num
theorem bi (f:Coeff) (r:ℝ):badInfinity (Wheel.bias f r)↔badInfinity f:=by
  have hh (p:Plane):hom (Wheel.bias f r) p 0=hom f p 0:=by simp [hom,Wheel.bias]
  have ht (p:Plane):turn (Wheel.bias f r) p=turn f p:=by simp [turn,Wheel.bias]
  simp only [badInfinity,ang,ht,hh]
theorem lift (f:Coeff) (he:Sct.Face (Wheel.bias f (-1))):¬badInfinity f ∧ leadingTag f=0:=by
  have hi:=he.sector.infty
  have hb:leadingTag (Wheel.bias f (-1))=leadingTag f:=by simp [leadingTag,Wheel.bias]
  exact ⟨fun h=>hi.1 ((bi _ _).mpr h),hb.symm.trans hi.2.2⟩
theorem vertical (f:Coeff) (hz:vel f 0=0) (hq:f 3=1/2) (hc:f 5=1)
    (hh:f 7=1) (hn:f 8<0) (hl:f 9=0) (hv:f 10=1) (hz':f 11=0):Sct.Face f:=by
  apply horizontal hz hl <;>simp [hq,hc,hh,hv,hz',hn]<;>norm_num
theorem bit:Sct.Face (Wheel.bias pole (-1)):=by
  apply vertical _ (by simp [Wheel.bias_vel,monic.1]) <;> simp [pole,rail,Wheel.bias]
theorem radial:¬badInfinity pole ∧ leadingTag pole=0:=lift pole bit
theorem spinPole:Rotor pole:=by
  have hf:Node.Focus (jac pole 0):=by rw [Node.Focus,trace_jac,determinant_jac,monic.2.1,monic.2.2];norm_num
  exact ⟨monic.1,fun _ hn=>pos_of_mul_pos_right (hf.sign hn) (by simp [jac,pole,rail])⟩
theorem locations (he:vel pole p=0):p=0 ∨ p=(0,1) ∨ p=(-5/2,-1) ∨ p=(-8/5,-1):=by
  obtain ⟨x,y⟩:=p
  have hu:=congrArg Prod.fst he;have hv:=congrArg Prod.snd he
  simp [vel,hom,pole,rail] at hu hv
  rcases mul_eq_zero.mp (show x*(y+1)=0 by linarith only [hv]) with rfl|hy
  · rcases mul_eq_zero.mp (show y*(y-1)=0 by linarith only [hu]) with rfl|hy
    · exact .inl rfl
    rw [sub_eq_zero.mp hy];exact .inr (.inl rfl)
  have h:y= -1:=by linarith only [hy]
  subst y
  right;right
  rcases mul_eq_zero.mp (show (x+5/2)*(x+8/5)=0 by linarith only [hu]) with h|h
  · left;ext <;>simp;linarith only [h]
  right;ext <;>simp;linarith only [h]
theorem simple:SimpleZeros pole:=by
  intro p hz;rcases locations hz with rfl|rfl|rfl|rfl <;>simp [det,pole,rail] <;>norm_num
theorem isolated:Lagoon.IsolatedF pole:=by
  intro p hz hn;rcases locations hz with rfl|rfl|rfl|rfl
  · exact (hn rfl).elim
  all_goals simp [tr,det,pole,rail];norm_num
theorem away:Node.Elliptic.falling pole:=by
  intro p hz hn;rcases locations hz with rfl|rfl|rfl|rfl
  · exact (hn rfl).elim
  all_goals simp [tr,pole,rail]<;>norm_num
theorem port:Lagoon.Port pole:=⟨spinPole,monic.2.2.symm ▸ one_pos,simple,radial.1,radial.2,
  isolated.uniform (leading_of_good_infinity radial.1) simple monic.1⟩
end Sheet.Bow
end Chambers.Sct.Inlet
