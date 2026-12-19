import ZephyrDikeHeavy261
import AscendValeStep261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Dike
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (horiz)
open Stream.Rill (total read body wind)
open Slope (Peak dry cost₀ price)
variable {p d:Params} {m:Plane} {x y s t ℓ:ℝ}
open ChamberCoercive (step drive num loss eta)
open Motion (col)
namespace Grid
variable (b:Grid p) {u:Base}

theorem active (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hx:Cross d m x)
    (hd:deriv (Duets.D d m) x≤0) (hv:b.Valid d) (hs:0<s) (hr:b.T≤d.A→s=price d)
    (hl:ℓ=0∨ℓ=b.τ) (he:b.fee ℓ (read d)=0):col (b.fee ℓ) (flow d s t) (read d)<0:=by
  rcases hl with rfl|rfl
  · exact b.zero_deriv w hq hc hs _ he
  have ha:b.T≤d.A:=by
    by_contra! ha
    rw [b.fee_eq hq hc,sub_eq_zero] at he
    exact (b.early w ha hv.1).ne he
  rw [hr ha];exact b.heavy w hq hc hx hd ha hv t he
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z:E} {F:E×ℝ→Base}
theorem protects {v:Base} (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hv:b.Valid d)
    (hh:∀ℓ,ℓ=0∨ℓ=b.τ→b.fee ℓ (read d)=0→col (b.fee ℓ) v (read d)<0)
    (hF:ContDiffAt ℝ 1 F (z,0)) (he:F (z,0)=read d) (hD:HasDerivAt (fun t=>F (z,t)) v 0):
    ∀ᶠq in 𝓝 (z,0),0<q.2→b.Valid (Stream.Rill.body p (F (q.1,0)))→b.Strict (Stream.Rill.body p (F q)):=by
  have ht (ℓ:ℝ) (hl:ℓ=0∨ℓ=b.τ) (hb:b.fee ℓ (read d)≤0):
      ∀ᶠq in 𝓝 (z,0),0<q.2→b.fee ℓ (F (q.1,0))≤0→b.fee ℓ (F q)<0:=by
    have hw:=b.reg w hq ℓ
    rw [←he] at hw
    have hk:=hw.comp (z,0) hF
    rcases hb.eq_or_lt with hg|hg
    · have ha:HasDerivAt (fun t=>b.fee ℓ (F (z,t))) (col (b.fee ℓ) v (read d)) 0:=by
        rw [←he];exact (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ hD
      have ht:=Basin.Vale.signed_c₁ (b:=false) hk (ha.deriv.trans_lt (hh _ hl hg))
      exact ht.mono (fun q h hq hb=>(sub_neg.mp (h hq)).trans_le hb)
    have hg:(b.fee ℓ ∘ F) (z,0)<0:=by rw [Function.comp_apply,he];exact hg
    exact (hk.continuousAt.eventually_lt_const hg).mono (fun _ h _ _=>h)
  have hs:∀ᶠq in 𝓝 (z,0),Sun (Stream.Rill.body p (F q)):=
    (hF.continuousAt.fst.eventually_const_lt (show 0<(F (z,0)).1 by rw [he];exact w.pos)).mono
      (fun _ h=>Stream.Rill.sun b.orig.toSun h)
  have hj:ContinuousAt (fun q:E×ℝ=>(q.1,(0:ℝ))) (z,0):=by fun_prop
  obtain ⟨h₁,h₂⟩:=(b.valid_eq hq hc).mp hv
  filter_upwards [ht 0 (.inl rfl) h₁,ht b.τ (.inr rfl) h₂,hs,hj.eventually hs] with q h₁ h₂ hs hj hp hg
  have hk:=(b.valid_eq (d:=Stream.Rill.body p (F (q.1,0))) rfl rfl).mp hg
  rw [Stream.Rill.read_body hj] at hk
  apply (b.strict_eq (d:=Stream.Rill.body p (F q)) rfl rfl).mpr
  rw [Stream.Rill.read_body hs];exact ⟨h₁ hp hk.1,h₂ hp hk.2⟩
theorem improves (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hx:Cross d m x)
    (hd:deriv (Duets.D d m) x≤0) (hv:b.Valid d) (hs:0<s) (hr:b.T≤d.A→s=price d)
    (hF:ContDiffAt ℝ 1 F (z,0)) (he:F (z,0)=read d) (hD:HasDerivAt (fun u=>F (z,u)) (flow d s t) 0):
    ∀ᶠq in 𝓝 (z,0),0<q.2→b.Valid (Stream.Rill.body p (F (q.1,0)))→b.Strict (Stream.Rill.body p (F q)):=
  b.protects w hq hc hv (fun _ h=>b.active w hq hc hx hd hv hs hr h) hF he hD
end Grid
end Chambers.Ascend.Dune.Zephyr.Dike