import InletTest261
import CrowdUniqueness261
import SctSeal261
import HoldReverse261

/-! We allow the unoccupied equilibrium of positive index to move. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Fence.Crowd (Only focal)
def Uniform (f:Coeff):=∀ᶠ g in 𝓝 f,vel g 0=0 → Only g 0
theorem Uniform.near (h:Uniform f):∀ᶠ g in 𝓝 f,Uniform g:=eventually_eventually_nhds.mpr h
theorem Uniform.only (h:Uniform f) (he:vel f 0=0):Only f 0:=h.self_of_nhds he

theorem Uniform.flip (h:Uniform f):Uniform (reverse f):=by
  have ht:Tendsto reverse (𝓝 (reverse f)) (𝓝 f):=by simpa only [reverse_twice] using reverse_cont.tendsto (reverse f)
  filter_upwards [ht.eventually h] with u hu he p hp
  have hh:=hu ((Hold.reverse_base _).mpr he) _ (hp.rev.push (mirror_push (-u)))
  have e:act mirror2 p+0=flipY p:=by ext <;> simp [act,mirror2,flipY]
  rw [e] at hh
  rw [←flipY_twice p,hh,flipY_zero]

theorem Uniform.away (h:Uniform f) (he:vel f 0=0) (hd:0<det f 0) (hn:p≠0):Spoke.Gone f p:=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists he hd.ne'
  let L:=fun z:Coeff=>change Id2 (-a z) z
  have hc:ContinuousAt L f:=change_contAt continuousAt_const ha.continuous.neg continuousAt_id id_pos.ne'
  have he:L f=f:=by unfold L;rw [ha.start,neg_zero,change_id]
  have hi:=hc.tendsto
  rw [he] at hi
  have ht:=ha.continuous.eventually_ne (show a f≠p by rw [ha.start];exact hn.symm)
  filter_upwards [ha.solves,hi.eventually h,ht] with k hk hD hv hAt
  have hp:=change_spec Id2 (-a k) k id_pos.ne'
  have he:=hp.forward (a k)
  change vel k (a k)=0 at hk
  rw [act_id,add_neg_cancel,hk,act_zero] at he
  have hn:=hD he _ (hAt.push hp)
  rw [act_id,←sub_eq_add_neg,sub_eq_zero] at hn
  exact hv hn.symm

def Positive (f:Coeff):=∀p,vel f p=0 → 0<(jac f p).1.2
theorem Positive.only (h:Positive f) (hr:Rotor f):Only f 0:=by
  intro p hp
  by_contra hn
  have hf:Node.Focus (jac f p):=by rw [Node.Focus,trace_jac,determinant_jac];exact focal hp
  have hu:=pos_of_mul_pos_right (hf.sign hn) (h p hp.zero).le
  have hw:initial f p+wedge p (act (jac f p) p)=2*wedge p (vel f p-vel f 0):=by
    simp [initial,jac,wedge,act,vel,hom];ring
  have hz:wedge p (vel f p-vel f 0)=0:=by simp [hp.zero,hr.base,wedge]
  linarith only [hu,hw,hz,hr.rot p hn]
theorem Positive.near (h:Positive f) (hl:LeadingRegular f) (hs:SimpleZeros f):∀ᶠ g in 𝓝 f,Positive g:=by
  obtain ⟨b,hb,hbij⟩:=Zeros.exists_bijections hl hs
  have hh:∀ᶠ g in 𝓝 f,∀p∈zeros f,0<(jac g (b p g)).1.2:=by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    have hc:Continuous (fun w:Coeff×Plane=>(jac w.1 w.2).1.2):=by unfold jac;fun_prop
    have ht:Tendsto (fun g=>(g,b p g)) (𝓝 f) (𝓝 (f,p)):=by
      simpa only [id_eq,(hb p hp).start] using (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    exact ht.eventually (hc.continuousAt.eventually_const_lt (h _ hp))
  filter_upwards [hh,hbij] with g hh he p hp
  obtain ⟨q,hq,rfl⟩:=he.2.2 hp
  exact hh _ hq
theorem Positive.uniform (h:Positive f) (hr:Rotor f) (hi:¬badInfinity f) (hs:SimpleZeros f):Uniform f:=by
  filter_upwards [h.near (leading_of_good_infinity hi) hs,hr.near] with g hh hg he
  exact hh.only (hg he)
end Lagoon
end Chambers.Sct.Inlet
