import DuplexCoalescence261

/-! Uniform analytic coordinates for a marked intercept segment. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.One.Stable (Cross Drive)
open Two (model σ Bay spec)
variable {p : Params} {m n : Plane} {r t : ℝ}

structure Guide (p : Params) (t : ℝ) (m : Plane) where
  a : ℝ → Plane
  anchor : a t=m
  smooth : AnalyticAt ℝ a t
  zeros : ∀ᶠ s in 𝓝 t,(go p s).field.eval (a s)=0 ∧ 0<(a s).2

def path (p : Params) (s : ℝ) : Ascend.Base := (p.A,p.e,p.j-s*p.R p.A)
theorem lane (p : Params) (s : ℝ) : Ascend.fit p (path p s)=go p s := (goes p s).symm
theorem analytic (p : Params) : ContDiff ℝ ω (path p) := by unfold path;fun_prop

theorem guide (h : Bay p) (he : (go p t).field.eval m=0) (hy : 0<m.2)
    (hd : 0<(go p t).field.det m) : Nonempty (Guide p t m) := by
  rw [←lane] at he hd
  obtain ⟨a,ha,hs,hv,_⟩ := Ascend.branch h.range.2.2.2 hy he hd
  refine ⟨⟨a ∘ path p,ha,hs.comp (analytic p).contDiffAt.analyticAt,?_⟩⟩
  filter_upwards [(analytic p).continuous.continuousAt.eventually
    (hv.and (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ hy))))] with s hr
  rwa [lane] at hr

def Guide.D (g : Guide p t m) (v : Plane) := σ (go p v.2) (g.a v.2) v.1
theorem Guide.eq (g : Guide p t m) : (fun x => g.D (x,t))=σ (go p t) m := by simp [D,g.anchor]
theorem Guide.reg (g : Guide p t m) (h : Cross (go p t) m r) : AnalyticAt ℝ g.D (r,t) := by
  have hc : ContDiff ℝ ω (fun u => FourCycles.Flow.coefficients (go p u).field) := by
    simpa only [Function.comp_def,lane] using (Ascend.fit_reg p).comp (analytic p)
  exact (Ascend.regular_ray hc.contDiffAt.analyticAt g.smooth
    (by rw [g.anchor];exact h.ray) (by rw [g.anchor];exact h.zero)).1

theorem Guide.push (g : Guide p t m) (h : Bay p) (hr : p.R p.A<0) (hv : Two.Touch (go p t) m r) :
    0<deriv (fun s => g.D (r,s)) t := by
  have hG : Cross ((lift p).shift p t) (g.a t) r := by rw [g.anchor];exact hv.1
  have hR : deriv (FourCycles.rayReturn ((lift p).shift p t).field (g.a t)) r=1 := by
    rw [g.anchor];exact sub_eq_zero.mp ((FourCycles.Confinement.delta_eq hv.1.ray hv.1.zero).symm.trans hv.2)
  exact (lift p).increases g.smooth ⟨h.A,h.q⟩ (fun y _ => (eval_lift p y).symm ▸ neg_pos.mpr hr) hG hR

theorem Guide.near (g : Guide p t m) {l : Ultrafilter ℕ} {u : ℕ → ℝ} {a : ℕ → Plane}
    (ht : Tendsto u l (𝓝 t)) (hv : ∀i,Strong (go p (u i)) (a i)) :
    g.a ∘ u =ᶠ[l] a ∧ Tendsto a l (𝓝 m) := by
  have he : g.a ∘ u =ᶠ[l] a := by
    filter_upwards [ht.eventually g.zeros] with i hi
    exact (hv i).only _ hi.1 hi.2
  exact ⟨he,by simpa only [g.anchor] using (g.smooth.continuousAt.tendsto.comp ht).congr' he⟩

theorem Guide.no_collapse (g : Guide p t m) (hp : Bay p) (hr : p.R p.A<0) (hc : Two.Touch (go p t) m r)
    (hn : ∀ᶠ x in 𝓝 r,x≤r → σ (go p t) m x≤0) (hs : ∀ x,Cross (go p t) m x → x=r)
    {l : Ultrafilter ℕ} {u : ℕ → ℝ} {a : ℕ → Plane}
    (ht : Tendsto u l (𝓝 t)) (h₁ : ∀i,u i<t) (hv : ∀i,Strong (go p (u i)) (a i))
    (v : ∀i, Pair (go p (u i)) (a i))
    (hL : Tendsto (fun i => (v i).lo) l (𝓝 r)) (hR : Tendsto (fun i => (v i).hi) l (𝓝 r)) : False := by
  have hne : ∀ᶠ x in 𝓝 r, g.D (x,t)=0 → x=r := by
    have hb : ∀ᶠ x in 𝓝 r,FourCycles.Confinement.HasRay (go p t).field m x :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hc.1.ray.family hc.1.zero).2
    filter_upwards [hb] with x hx he
    exact hs _ ⟨hc.1.zero,hc.1.pos,hx,sub_eq_zero.mp ((congrFun g.eq x).symm.trans he)⟩
  have hf := from_left (g.reg hc.1) ((congrFun g.eq r).trans (sub_eq_zero.mpr hc.1.fix)) (g.push hp hr hc)
    (hn.mono (fun x hx hy => (congrFun g.eq x).trans_le (hx hy))) hne
  obtain ⟨i,hi,hi'⟩ := (((hL.prodMk_nhds (hR.prodMk_nhds ht)).eventually hf).and (g.near ht hv).1).exists
  have he : g.a (u i)=a i := hi'
  apply hi (h₁ i) (v i).lt
  · change σ _ (g.a (u i)) _=0;rw [he];exact sub_eq_zero.mpr (v i).left.fix
  change σ _ (g.a (u i)) _=0;rw [he];exact sub_eq_zero.mpr (v i).right.fix
end Chambers.Fence.Port