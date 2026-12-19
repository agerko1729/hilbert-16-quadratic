import SkiesWaveScore261
import SkiesWaveSlopes261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Jet.Patch (line)
variable {p:ℝ} {x:Box} {S:Set Plane}
theorem degree (h:Base p x) {z:ℝ} (hz: -1≤z) (hb:z<b x):0<G x z:=
  mul_pos (mul_pos (sub_pos.mpr (hb.trans h.outer)) (sub_pos.mpr hb)) (by linarith only [h.side,hz])
abbrev Rider:=Box×Plane
def ride (p:ℝ) (x:Box) (e:ℝ) (v:Rider×ℝ):=signed p x e v.1.2.1 v.1.2.2 v.2 v.1.1 0 0
theorem drive_c (q:Plane) (e:ℝ) (hG:G x q.1≠0):ContDiffAt ℝ 1 (ride p x e) ((x,q),0):=by
  have ht:ContDiff ℝ 1 (fun v:Box×Plane=>W p v.1 v.2.1 v.2.2):=by
    unfold W f d G t T a b c;fun_prop
  have hx:ContDiffAt ℝ 1 (φ p x) q.1:=by
    unfold φ;exact (contDiffAt_id.mul (by unfold M;fun_prop)).div (by unfold G;fun_prop) hG
  have hf:ContDiffAt ℝ 1 (φ' p x) q.1:=by
    unfold φ';apply ContDiffAt.div _ (by unfold G;fun_prop) hG
    unfold M M' G';fun_prop
  unfold ride signed top' top run scale coef ψ ψ' χ W f d dz G t T a b c line
  fun_prop
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem falls {F:E×ℝ→ℝ} {x:E} {d:ℝ} (h:ContDiffAt ℝ 1 F (x,0))
    (hd:HasDerivAt (fun u:ℝ=>F (x,u)) d 0) (hp:0<d):
    ∀ᶠ z:E×ℝ in 𝓝 (x,0),z.2<0→F z<F (z.1,0):=by
  have hi:HasDerivAt (fun u:ℝ=>(x,u)) (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hu:=(h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hi
  have he:fderiv ℝ F (x,0) (0,1)=d:=hu.unique hd
  have ht:Tendsto (fun z:E×ℝ=>(z,(z.1,(0:ℝ)))) (𝓝 (x,0)) (𝓝 ((x,0),(x,0))):=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).tendsto _
  filter_upwards [ht.eventually ((h.hasStrictFDerivAt one_ne_zero).isLittleO.bound (half_pos hp))] with z hz hq
  change ‖F z-F (z.1,0)-fderiv ℝ F (x,0) (z-(z.1,0))‖≤d/2*‖z-(z.1,0)‖ at hz
  rw [show z-(z.1,0)=z.2 • ((0,1):E×ℝ) by ext <;>simp,map_smul,he,norm_smul,
    show ‖((0,1):E×ℝ)‖=1 by simp [Prod.norm_def],smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg hq] at hz
  linarith only [(abs_le.mp hz).2,mul_neg_of_pos_of_neg hp hq]
set_option maxHeartbeats 1000000 in
theorem sweep (h:Range p x) (hS:IsCompact S) (hs:∀q∈S, -1≤q.1 ∧ q.1<b x ∧ q≠0):
    ∃e>0,∀ᶠ v:Box×ℝ in 𝓝 (x,0),v.2<0→∀q∈S,signed p x e q.1 q.2 v.2 v.1 0 0<0:=by
  have he:∀ᶠ e in 𝓝 (0:ℝ),∀q∈S,0<e→0<press p x e q.1 q.2:=by
    apply hS.eventually_forall_of_forall_eventually
    exact fun q hq=>boost h q (hs _ hq).2.2
  obtain ⟨e,he,ht⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨e,he,?_⟩
  have hv:∀ᶠ v:Box×ℝ in 𝓝 (x,0),∀q∈S,v.2<0→signed p x e q.1 q.2 v.2 v.1 0 0<0:=by
    apply hS.eventually_forall_of_forall_eventually
    intro q hq
    have hd:=(degree h.toBase (hs q hq).1 (hs q hq).2.1).ne'
    have hr:HasDerivAt (fun s=>ride p x e ((x,q),s)) (press p x e q.1 q.2) 0:=by
      unfold ride
      exact momentum (e:=e) (u:=q.2) h hd
    have hh:=falls (E:=Rider) (d:=press p x e q.1 q.2) (x:=(x,q)) (F:=ride p x e) (drive_c (x:=x) (p:=p) q e hd) hr (ht q hq he)
    have hc:Continuous (fun y:(Box×ℝ)×Plane=>((y.1.1,y.2),y.1.2)):=by fun_prop
    filter_upwards [(hc.tendsto ((x,0),q)).eventually hh] with u hu hp
    simpa only [ride,same] using hu hp
  exact hv.mono (fun _ hg hp q hq=>hg q hq hp)
theorem detune (h:Base p x) (hS:IsCompact S) (hs:∀q∈S, -1≤q.1 ∧ q.1<b x)
    {e l:ℝ} {y:Box} (hv:∀q∈S,signed p x e q.1 q.2 l y 0 0<0):
    ∀ᶠ u:Plane in 𝓝 (0,0),∀q∈S,signed p x e q.1 q.2 l y u.1 u.2<0:=by
  apply hS.eventually_forall_of_forall_eventually
  intro q hq
  have hd:=(degree h (hs q hq).1 (hs q hq).2).ne'
  have hx:ContinuousAt (φ p x) q.1:=(Dφ hd).continuousAt
  have hf:ContinuousAt (φ' p x) q.1:=by
    unfold φ';apply ContinuousAt.div _ (by unfold G;fun_prop) hd
    unfold M M' G';fun_prop
  have hc:ContinuousAt (fun v:Plane×Plane=>signed p x e v.2.1 v.2.2 l y v.1.1 v.1.2) ((0,0),q):=by
    unfold signed top' top run scale coef ψ ψ' χ W f d dz G;fun_prop
  exact hc.eventually_lt_const (hv q hq)
end Chambers.Skies.Median.Coast.Wave