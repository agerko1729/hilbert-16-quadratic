import JettyChoice261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Vale (straight)
variable {v:Patch} {b:Bool} {d:Base} {g:Patch→ℝ}
def flank (b:Bool) (z:ℝ):=if b then 0≤z else z≤0
theorem gain (h:AnalyticAt ℝ g v) (hd:signed b (fderiv ℝ g v (0,d))):
    ∀ᶠ z:Patch×ℝ in 𝓝 (v,0),0<z.2 → flank b (g z.1) → g (straight d z)≠0:=by
  let G:=g ∘ straight d
  have h₀:straight d (v,0)=v:=by simp [straight]
  have hH:AnalyticAt ℝ (straight d) (v,0):=by apply ContDiffAt.analyticAt;unfold straight;fun_prop
  have hh:AnalyticAt ℝ G (v,0):=h.comp_of_eq hH h₀
  have hw:HasDerivAt (fun t:ℝ=>straight d (v,t)) (0,d) 0:=
    (hasDerivAt_const (0:ℝ) v.1).prodMk (Duets.OneEach.L_rate d v.2 0)
  have ht:HasDerivAt (fun t=>G (v,t)) (fderiv ℝ g v (0,d)) 0:=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw h₀.symm
  have hv:signed b (deriv (fun t=>G (v,t)) 0):=by rw [ht.deriv];exact hd
  filter_upwards [signed_step hh hv] with z hz ht hf he
  specialize hz ht
  simp only [G,Function.comp_apply,Vale.straight_start,he,zero_sub] at hz
  cases b
  · exact (neg_neg_iff_pos.mp hz).not_ge hf
  exact (neg_pos.mp hz).not_ge hf
open Sct.Jump.Wire.Flex (Panel)
theorem clear {u:Patch} {k:Sct.Jump.Knot u} (P:Panel u k) (hv:P.Rails v)
    (w:Curl (Basin.form v) m L I J) (hh:LeastSide (Basin.form v))
    (hg:0<Trident.G (Basin.form v)) (hc:P.gap v≠0):model (Basin.form v)∈U:=by
  have h:Trident.Sound (Basin.form v) m:=⟨Basin.negative (w.least hh),hh.right,w.zero,good_det w.good,w.pos⟩
  exact w.regular hh (fun he=>hc (detects P hv h w.sink.le hg he))
end Chambers.Jetty