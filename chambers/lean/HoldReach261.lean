import HoldPath261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Cut
variable {f:Coeff} {P Q F:Base} {B:Plane} {l r:ℝ}
def space (f:Coeff):Set Base:={P|state f P}
theorem inside (h:Rich.pool P):∀ᶠ w:Base×Base×ℝ in 𝓝 (P,F,0),
    ∀s∈Ioc 0 w.2.2,Rich.pool (w.1+s • w.2.1):=by
  let q:=fun u:(Base×Base×ℝ)×ℝ=>u.1.1+(u.2*u.1.2.2) • u.1.2.1
  have hc:Continuous q:=by unfold q;fun_prop
  have hh:∀ᶠ w:Base×Base×ℝ in 𝓝 (P,F,0),∀t∈Icc (0:ℝ) 1,Rich.pool (q (w,t)):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hv:q ((P,F,0),t)=P:=by simp [q]
    have hy:=hc.tendsto ((P,F,(0:ℝ)),t)
    rw [hv] at hy
    exact hy.eventually h.near
  filter_upwards [hh] with w hw s hs
  have ht:=hs.1.trans_le hs.2
  have hx:=hw (s/w.2.2) ⟨(div_pos hs.1 ht).le,(div_le_one ht).mpr hs.2⟩
  simpa only [q,div_mul_cancel₀ _ ht.ne'] using hx
theorem cone_reach (h:Rich.Box P r) (he:Pass P B l) (hs:P∈closure (space f)) :
    ∀ᶠ w:Base×ℝ in 𝓝 (E B,0),0<w.2 → P+w.2 • w.1∈interior (space f):=by
  have hp:=((air h).roll (f:=f) he).and (inside (F:=E B) ⟨r,h⟩)
  obtain ⟨T,hT,ho,h₀⟩:=mem_nhds_iff.mp hp
  have hc:Continuous (fun w:Base×ℝ=>(P,w)):=continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto (E B,0)).eventually (ho.eventually_mem h₀)] with w hw ht
  let x:=P+w.2 • w.1
  let J:=fun A X:Base=>(A,w.2⁻¹ • (X-A),w.2)
  have hj(A:Base):Continuous (J A):=by unfold J;fun_prop
  have hv:Continuous (fun A=>J A x):=by unfold J;fun_prop
  have he:J P x=(P,w):=by simp [J,x,ht.ne']
  have hm:J P x∈T:=by rwa [he]
  have hn:∃ᶠ A in 𝓝 P,state f A:=mem_closure_iff_frequently.mp hs
  obtain ⟨A,hA,hj'⟩:=(hn.and_eventually ((hv.tendsto P).eventually (ho.eventually_mem hm))).exists
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [((hj A).tendsto x).eventually (ho.eventually_mem hj')] with X hX
  obtain ⟨ha,hb⟩:=hT hX
  have hh:=ha ht hA hb
  simpa [J,space,ht.ne'] using hh
theorem reach (h:Rich.Box P r) (hs:P∈closure (space f)) {L:ℝ→Base} (h₀:L 0=P)
    (hl:HasDerivAt L (E (steer P r)) 0) :∀ᶠ t in 𝓝[>] (0:ℝ),L t∈interior (space f):=by
  have hx:=hl.tendsto_slope_zero_right
  simp only [zero_add,h₀] at hx
  filter_upwards [(hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually
    (cone_reach h (pass h) hs),self_mem_nhdsWithin] with t ht hp
  have he:0<t:=hp
  simpa only [id_eq,smul_smul,mul_inv_cancel₀ he.ne',one_smul,add_sub_cancel] using ht he
end Chambers.Sct.Hold