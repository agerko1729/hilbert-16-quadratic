import AscendBasinStrict261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
structure Curl (p : Params) (m : Plane) (L I J : ℝ) : Prop where
  zero : p.field.eval m=0
  pos : 0<m.2
  sink : p.field.trace m<0
  li : L<I
  ij : I<J
  ret : ∀ s∈Icc L J,HasRay p.field m s
  left : δ p m L<0
  up : 0<δ p m I
  down : δ p m J<0

namespace Curl
variable (w:Curl p m L I J)
include w
theorem no_four (u:Cross p m x) (v:Cross p m y) (a:Cross p m z) (b:Cross p m t)
    (h:x<y) (k:y<z) (j:z<t):False:=by
  let R:Stack p m:=⟨x,y,z,h,k,u,v,a,w.sink.ne⟩
  have he:t=x ∨ t=y ∨ t=z:=R.all ⟨b.ray,sub_eq_zero.mpr b.fix⟩
  rcases he with he|he|he <;> linarith
theorem lift (h:x<y) (hl:L≤x) (hr:y≤J) (he:δ p m x≤0) (hk:0≤δ p m y):
    ∃ z∈Icc x y,Cross p m z ∧ 0≤deriv (δ p m) z:=by
  have ha (r:ℝ) (hv:r∈Icc x y):=w.ret r ⟨hl.trans hv.1,hv.2.trans hr⟩
  obtain ⟨r,hv,he,hd⟩:=find_cross true (f:=δ p m) h
    (fun r hr=>((ha r hr).regular w.zero).1.sub analyticAt_id) ⟨he,hk⟩
  exact ⟨r,hv,⟨w.zero,w.pos,ha _ hv,sub_eq_zero.mp he⟩,hd⟩
theorem drop (h:x<y) (hl:L≤x) (hr:y≤J) (he:0≤δ p m x) (hk:δ p m y≤0):
    ∃ z∈Icc x y,Cross p m z ∧ deriv (δ p m) z≤0:=by
  have ha (r:ℝ) (hv:r∈Icc x y):=w.ret r ⟨hl.trans hv.1,hv.2.trans hr⟩
  obtain ⟨r,hv,he,hd⟩:=find_cross false (f:=δ p m) h
    (fun r hr=>((ha r hr).regular w.zero).1.sub analyticAt_id) ⟨he,hk⟩
  exact ⟨r,hv,⟨w.zero,w.pos,ha _ hv,sub_eq_zero.mp he⟩,hd⟩
theorem keeps {a : Base → Plane} (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p))
    (he : ∀ᶠ v in 𝓝 (base p),(fit p v).field.eval (a v)=0) :
    ∀ᶠ v in 𝓝 (base p),Curl (fit p v) (a v) L I J := by
  have hh : ∀ s∈Icc L J,HasRay (fit p (base p)).field (a (base p)) s := by rw [original,ha];exact w.ret
  have h₀ : (fit p (base p)).field.eval (a (base p))=0 := by rw [original,ha];exact w.zero
  have hv (x : ℝ) (hx : x∈Icc L J) :
      Tendsto (fun v => δ (fit p v) (a v) x) (𝓝 (base p)) (𝓝 (δ p m x)) := by
    have hc := (fixed_ray hs (hh x hx) h₀).tendsto
    rw [original,ha] at hc
    exact hc
  have hg : ContinuousAt (fun v => (fit p v).field.trace (a v)) (base p) := by
    have ht := hs.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hs' : (fit p (base p)).field.trace (a (base p))<0 := by rw [original,ha];exact w.sink
  have hu := w.li.trans w.ij
  filter_upwards [he,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ w.pos)),
    hg.eventually_mem (Iio_mem_nhds hs'),fixed_band hs hh h₀,
    (hv _ ⟨le_rfl,hu.le⟩).eventually (Iio_mem_nhds w.left),
    (hv _ ⟨w.li.le,w.ij.le⟩).eventually (Ioi_mem_nhds w.up),
    (hv _ ⟨hu.le,le_rfl⟩).eventually (Iio_mem_nhds w.down)] with v he hp ht hr h₁ h₂ h₃
  exact ⟨he,hp,ht,w.li,w.ij,hr,h₁,h₂,h₃⟩
end Curl
end Chambers.Ascend.Basin