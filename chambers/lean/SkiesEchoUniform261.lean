import SkiesEchoScore261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Jet.Patch (line)
variable {p:ℝ} {x:Box} {S:Set Plane}
def ride (p:ℝ) (x:Box) (e:ℝ) (v:Rider×ℝ):=signed p x e v.1.2.1 v.1.2.2 v.2 v.1.1 0 0
theorem aux {z:ℝ} (hG:G x z≠0):ContDiffAt ℝ 1 (J x) z∧ContDiffAt ℝ 1 (J' x) z:=by
  have h₁:c x+z≠0:=right_ne_zero_of_mul hG
  have h₂:=pow_ne_zero 2 h₁
  unfold J J';constructor <;>fun_prop (disch:=assumption)
theorem drive_c (q:Plane) (e:ℝ) (hG:G x q.1≠0):ContDiffAt ℝ 1 (ride p x e) ((x,q),0):=by
  have ht:ContDiff ℝ 1 (fun v:Box×Plane=>W p v.1 v.2.1 v.2.2):=by
    unfold W f d G t T a b c;fun_prop
  have hx:ContDiffAt ℝ 1 (φ p x) q.1:=by
    unfold φ;exact (contDiffAt_id.mul (by unfold M hinge;fun_prop)).div (by unfold G;fun_prop) hG
  have hf:ContDiffAt ℝ 1 (φ' p x) q.1:=by
    unfold φ';apply ContDiffAt.div _ (by unfold G;fun_prop) hG
    unfold M M' hinge G';fun_prop
  have hJ:=aux hG
  have hA:=hJ.1
  have hB:=hJ.2
  unfold ride signed top' top run scale coef ψ ψ' χ W f d dz G t T a b c line
  fun_prop
set_option maxHeartbeats 1000000 in
theorem sweep (h:Force p x) (hS:IsCompact S) (hs:∀q∈S, -1≤q.1 ∧ q.1<b x ∧ q≠0):
    ∃e>0,∀ᶠ v:Box×ℝ in 𝓝 (x,0),v.2<0→∀q∈S,signed p x e q.1 q.2 v.2 v.1 0 0<0:=by
  have he:∀ᶠ e in 𝓝 (0:ℝ),∀q∈S,0<e→0<press p x e q.1 q.2:=by
    apply hS.eventually_forall_of_forall_eventually
    exact fun q hq=>boost h q (hs _ hq)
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
    unfold M M' hinge G';fun_prop
  have hA:=(aux hd).1.continuousAt
  have hB:=(aux hd).2.continuousAt
  have hc:ContinuousAt (fun v:Plane×Plane=>signed p x e v.2.1 v.2.2 l y v.1.1 v.1.2) ((0,0),q):=by
    unfold signed top' top run scale coef ψ ψ' χ W f d dz G;fun_prop
  exact hc.eventually_lt_const (hv q hq)
end Chambers.Skies.Median.Coast.Wave.Echo