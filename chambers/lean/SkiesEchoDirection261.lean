import SkiesEchoWarp261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
variable {p C e l s t d h:ℝ} {x y:Box} {P:ℝ→Space} {q:Plane}
def Walk (p C:ℝ) (x:Box) (e l:ℝ) (P:ℝ→Space):=out p C x e l ∘ affine ∘ P
def pace (p C:ℝ) (x:Box) (e l:ℝ) (y:Box) (s:ℝ) (P:ℝ→Space) (t:ℝ):=
  let v:=rad C (affine (P t))
  vec p C x e l v.1 v.2 (W p y v.1 v.2+s*v.2) (P t).2
structure Span (p:ℝ) (x:Box) (l d:ℝ):Prop where
  root:Base p x
  inner:d≤b x
  ratio:∀z∈Icc (-1) d,0<scale p x z l
namespace Span
variable (hx:Span p x l d)
include hx
theorem pass (hq:q∈zone C d):G x (rad C q).1≠0 ∧ 0<1+top p x (rad C q).1 l:=by
  have hz:0<1+(rad C q).1:=xpos hq.1
  have hf: -1≤(rad C q).1:=by linarith only [hz]
  rw [top_scale]
  exact ⟨(degree hx.root hf (hq.2.trans_le hx.inner)).ne',mul_pos hz (hx.ratio _ ⟨hf,hq.2.le⟩)⟩
theorem walkD (hc:0<C) (hy:Base p y) (hp:Trajectory (g p C y s) P)
    (ht:0<(P t).2) (hq:affine (P t)∈zone C d):
    HasDerivAt (Walk p C x e l P) (pace p C x e l y s P t) t:=by
  let v:=rad C (affine (P t))
  have hz:0<1+v.1:=xpos hq.1
  have he:affine (P t)=xy C v.1 v.2:=(decode hc hq.1).symm
  have hh:=hp.affine_rate ht.ne'
  rw [he,formula hy hc hz] at hh
  exact changeD (P:=affine ∘ P) (t:=t) hc hz he (hx.pass hq).1 (hx.pass hq).2 hh
theorem pace_c (hc:0<C) (hp:ContinuousAt (affine ∘ P) t) (ht:ContinuousAt P t)
    (hq:affine (P t)∈zone C d):ContinuousAt (pace p C x e l y s P) t:=by
  let v:=rad C ∘ affine ∘ P
  have hv:ContinuousAt v t:=(wall hq.1).comp (f:=affine ∘ P) hp
  obtain ⟨hg,hm⟩:=hx.pass hq
  have h₁:ContinuousAt (φ p x) (v t).1:=(Dφ hg).continuousAt
  have h₂:ContinuousAt (φ' p x) (v t).1:=by
    unfold φ';apply ContinuousAt.div _ (by unfold G;fun_prop) hg
    unfold M M' hinge G';fun_prop
  have hz:0<1+(v t).1:=xpos hq.1
  change 0<1+top p x (v t).1 l at hm
  have hc₁:ContinuousAt (fun u=>top p x (v u).1 l) t:=by unfold top;fun_prop
  change ContinuousAt (fun u=>vec p C x e l (v u).1 (v u).2 (W p y (v u).1 (v u).2+s*(v u).2) (P u).2) t
  have hA:ContinuousAt (J x) (v t).1:=(aux hg).1.continuousAt
  have hB:ContinuousAt (J' x) (v t).1:=(aux hg).2.continuousAt
  unfold vec Dxy top' run coef ψ ψ' χ W f Wave.d dz G
  fun_prop (disch:=positivity)
theorem turn (hc:0<C) (hy:Base p y) (ha:Base p (line y (drive p x) l))
    (hp:Trajectory (g p C (line y (drive p x) l) h) P)
    (ht:0<(P t).2) (hq:affine (P t)∈zone C d)
    (hv:signed p x e (rad C (affine (P t))).1 (rad C (affine (P t))).2 l y s h<0):
    ∀ᶠu in 𝓝 t,DifferentiableAt ℝ (Walk p C x e l P) u ∧ ContinuousAt (deriv (Walk p C x e l P)) u ∧
      0≤wedge (vel (g p C y s) (Walk p C x e l P u)) (deriv (Walk p C x e l P) u):=by
  let Q:=Walk p C x e l P
  have hc':Continuous (affine ∘ P):=affine_cont hp ht
  have hu (u:ℝ) (hu:affine (P u)∈zone C d):DifferentiableAt ℝ Q u ∧ ContinuousAt (deriv Q) u:=by
    have he:deriv Q =ᶠ[𝓝 u] pace p C x e l (line y (drive p x) l) h P:=by
      filter_upwards [hc'.continuousAt.eventually_mem ((wall_open C d).mem_nhds hu)] with v hv
      exact (hx.walkD hc ha hp (hp.height_pos ht v) hv).deriv
    exact ⟨(hx.walkD hc ha hp (hp.height_pos ht u) hu).differentiableAt,
      (hx.pace_c hc hc'.continuousAt hp.cont.continuousAt hu).congr_of_eventuallyEq he⟩
  have hj:0<wedge (vel (g p C y s) (Q t)) (deriv Q t):=by
    have he:deriv Q t=pace p C x e l (line y (drive p x) l) h P t:=(hx.walkD hc ha hp ht hq).deriv
    rw [he]
    let v:=rad C (affine (P t))
    change 0<wedge _ (vec p C x e l v.1 v.2 _ _)
    have hl:0<1+top p x v.1 l:=(hx.pass hq).2
    rw [show Q t=xy C (top p x v.1 l) (run p x e v.1 v.2 l) from rfl,flux (z:=v.1) (u:=v.2) hc (xpos hq.1) hl hy]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos ht (sq_pos_of_pos hc))) hv) (pow_pos hl _)
  have hf:ContinuousAt (fun u=>wedge (vel (g p C y s) (Q u)) (deriv Q u)) t:=by
    have h₁:=(hu t hq).1.continuousAt
    have h₂:=(hu t hq).2
    unfold wedge vel hom;fun_prop
  filter_upwards [hf.tendsto.eventually (lt_mem_nhds hj),hc'.continuousAt.eventually_mem ((wall_open C d).mem_nhds hq)] with u hv hw
  exact ⟨(hu u hw).1,(hu u hw).2,hv.le⟩
end Span
end Chambers.Skies.Median.Coast.Wave.Echo