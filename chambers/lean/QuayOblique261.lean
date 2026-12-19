import QuayUnit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open FourCycles.Oblique (NegativeFrame)
theorem special (s:NegativeFrame p) (he:(Trident.other s).q= -1):4*p.q^2*p.C=1+p.q:=by
  change s.r/Oblique.c p s.r= -1 at he
  rw [div_eq_iff s.det.ne] at he
  unfold Oblique.c at he
  have hk:2*p.q*s.r= -1:=by linarith only [he]
  have hf:=s.root
  unfold Params.k at hf
  linear_combination (2*p.q*s.r*(1-p.q)-(1+p.q))*hk -4*p.q^2*hf
theorem many (h:Curl p m L I J) (hp:LeastSide p) (he:4*p.q^2*p.C≠1+p.q):0≤Trident.G p:=by
  obtain ⟨s⟩:=Oblique.negative_frame hp.left hp.right hp.theta
  have hs:=Trident.transformed s h.good h.pos h.sink (more h)
  rw [(Trident.names s ((negative (h.least hp)).negative_C hp.right)).1]
  exact Trident.limitLow hs s.Bpos s.Qlow (fun e=>he (special s e)) s.score
theorem existence (h:Index p) (hy:0<m.2) (he:p.field.eval m=0) (hd:0<p.field.det m):∃ a,Pin p m a:=by
  obtain ⟨a,ha,hb,hc,hd⟩:=Vale.branch (v:=code p) h.bank hy he hd
  exact ⟨a,ha,hb,hc,hd⟩
theorem generic (h:Curl p m L I J) (hp:LeastSide p):0≤Trident.G p:=by
  by_cases he:4*p.q^2*p.C=1+p.q
  swap;exact many h hp he
  have hu:=negative (h.least hp)
  obtain ⟨a,ha⟩:=existence hu.toIndex h.pos h.zero (good_det h.good)
  let F(t:ℝ):Patch:=((p.q,p.C+t),Ascend.base p)
  have hs:Tendsto F (𝓝[>] 0) (𝓝 (code p)):=by
    have hc:Continuous F:=by unfold F;fun_prop
    simpa [F,code] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hv:Tendsto (fun t=>Trident.G (Basin.form (F t))) (𝓝[>] 0) (𝓝 (Trident.G p)):=
    (Trident.cont_data hu hp.right m).1.tendsto.comp hs
  apply ge_of_tendsto hv
  filter_upwards [hs.eventually (Jetty.grows h hu.toIndex ha),hs.eventually (Trident.vicinity hu hp.right),
    eventually_mem_nhdsWithin] with t hh ht hz
  apply many hh ht.1
  change 4*p.q^2*(p.C+t)≠1+p.q
  exact ne_of_gt (by linarith only [he,mul_pos (sq_pos_of_ne_zero hp.right.ne) (show 0<t from hz)])

theorem Unit.cross (h:Unit p m x) (hp:LeastSide p) (ht:p.field.trace m<0):Trident.G p≠0:=by
  intro hn
  obtain ⟨s⟩:=Oblique.negative_frame hp.left hp.right hp.theta
  have hC:0<p.C:=(negative (h.least hp ht)).negative_C hp.right
  have hg:(Trident.other s).g=0:=(Trident.names s hC).1.symm.trans hn
  have hk:=Trident.push s
  have he:vel (model p) m=0:=(evalu ..).symm.trans h.zero
  have hz:tr (model p) m≠0:=(Ascend.trace ..).symm.trans_ne ht.ne
  have hs:(Trident.other s).q< -(1/2):=s.Qlow
  have hv:=Tests.line_clean hg (by linarith) (by linarith) s.Bpos.ne' s.Cpos.ne'
     ((hk.forward m).trans (by rw [he,Affine.act_zero])) ((hk.eigenvalues m).1.trans_ne hz)
  exact (Tests.Clean.unpush hk hv).no_neutral (fun _ hG=>(Corners.scope hp.right hC h.good).surround hG) h.neutral

end Chambers.Quay
