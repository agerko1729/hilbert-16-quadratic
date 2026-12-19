import AscendDuneBraidLimit261
import AscendBasinStrict261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {L I R:ℝ}
structure Beat (p:Params) (m:Plane) (L I R:ℝ):Prop where
  zero:p.field.eval m=0
  pos:0<m.2
  sink:p.field.trace m<0
  li:L<I
  ir:I<R
  ret:∀s∈Icc L R,HasRay p.field m s
  left:Δ p m L<0
  up:0<Δ p m I
  right:Δ p m R<0
namespace Beat
variable (w:Beat p m L I R)
include w
theorem up_root (hx:L≤x) (hy:y≤R) (he:x<y) (ha:Δ p m x≤0) (hb:0≤Δ p m y):
    ∃z∈Icc x y, Cross p m z∧0≤deriv (Δ p m) z:=by
  have h₀ (t:ℝ) (ht:t∈Icc x y):=w.ret t ⟨hx.trans ht.1,ht.2.trans hy⟩
  obtain ⟨z,hz,hg,hd⟩:=find_cross true (f:=Δ p m) he
    (fun t ht=>((h₀ _ ht).regular w.zero).1.sub analyticAt_id) ⟨ha,hb⟩
  exact ⟨z,hz,⟨w.zero,w.pos,h₀ z hz,sub_eq_zero.mp hg⟩,hd⟩
theorem down_root (hx:L≤x) (hy:y≤R) (he:x<y) (ha:0≤Δ p m x) (hb:Δ p m y≤0):
    ∃z∈Icc x y, Cross p m z∧deriv (Δ p m) z≤0:=by
  have h₀ (t:ℝ) (ht:t∈Icc x y):=w.ret t ⟨hx.trans ht.1,ht.2.trans hy⟩
  obtain ⟨z,hz,hg,hd⟩:=find_cross false (f:=Δ p m) he
    (fun t ht=>((h₀ _ ht).regular w.zero).1.sub analyticAt_id) ⟨ha,hb⟩
  exact ⟨z,hz,⟨w.zero,w.pos,h₀ z hz,sub_eq_zero.mp hg⟩,hd⟩

theorem no_four {a b c d:ℝ} (ha:Cross p m a) (hb:Cross p m b) (hc:Cross p m c) (hd:Cross p m d)
    (h₁:a<b) (h₂:b<c) (h₃:c<d):False:=by
  let u:Stack p m:=⟨a,b,c,h₁,h₂,ha,hb,hc,w.sink.ne⟩
  rcases u.all ⟨hd.ray,sub_eq_zero.mpr hd.fix⟩ with h|h|h
  · exact (h₁.trans (h₂.trans h₃)).ne' h
  · exact (h₂.trans h₃).ne' h
  exact h₃.ne' h
theorem roots:∃u∈Ioo L I,∃v∈Ioo I R,Cross p m u ∧ Cross p m v:=by
  obtain ⟨u,hu,hc,_⟩:=w.up_root le_rfl w.ir.le w.li w.left.le w.up.le
  obtain ⟨v,hv,hd,_⟩:=w.down_root w.li.le le_rfl w.ir w.up.le w.right.le
  have h₁:Δ p m u=0:=sub_eq_zero.mpr hc.fix
  have h₂:Δ p m v=0:=sub_eq_zero.mpr hd.fix
  exact ⟨_,⟨hu.1.lt_of_ne (fun e=>w.left.ne (e.symm ▸ h₁)),hu.2.lt_of_ne (fun e=>w.up.ne' (e ▸ h₁))⟩,
    _,⟨hv.1.lt_of_ne (fun e=>w.up.ne' (e.symm ▸ h₂)),hv.2.lt_of_ne (fun e=>w.right.ne (e ▸ h₂))⟩,hc,hd⟩
theorem locate (hx:Cross p m x) (hl:x∈Ioo L R):
    (x<I∧0≤deriv (Δ p m) x)∨(I<x∧deriv (Δ p m) x≤0):=by
  have hf:Δ p m x=0:=sub_eq_zero.mpr hx.fix
  obtain ⟨a,ha,b,hb,hu,hv⟩:=w.roots
  rcases (show x≠I from fun e=>w.up.ne' (e ▸ hf)).lt_or_gt with he|he
  · left;refine ⟨he,?_⟩
    by_contra! hn
    obtain ⟨u,h₁,h₂,h₃⟩:=w.up_root le_rfl hl.2.le hl.1 w.left.le hf.ge
    obtain ⟨v,h₄,h₅,h₆⟩:=w.up_root hl.1.le w.ir.le he hf.le w.up.le
    exact w.no_four h₂ hx h₅ hv (h₁.2.lt_of_ne (fun e=>hn.not_ge (e ▸ h₃)))
      (h₄.1.lt_of_ne (fun e=>hn.not_ge (e.symm ▸ h₆))) (h₄.2.trans_lt hb.1)
  right;refine ⟨he,?_⟩
  by_contra! hn
  obtain ⟨u,h₁,h₂,h₃⟩:=w.down_root w.li.le hl.2.le he w.up.le hf.le
  obtain ⟨v,h₄,h₅,h₆⟩:=w.down_root hl.1.le le_rfl hl.2 hf.ge w.right.le
  exact w.no_four hu h₂ hx h₅ (ha.2.trans_le h₁.1) (h₁.2.lt_of_ne (fun e=>hn.not_ge (e ▸ h₃)))
    (h₄.1.lt_of_ne (fun e=>hn.not_ge (e.symm ▸ h₆)))
theorem keeps {a : Base → Plane} (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p))
    (he : ∀ᶠ v in 𝓝 (base p),(fit p v).field.eval (a v)=0) :
    ∀ᶠ v in 𝓝 (base p),Beat (fit p v) (a v) L I R := by
  have hh : ∀ s∈Icc L R,HasRay (fit p (base p)).field (a (base p)) s := by rw [original,ha];exact w.ret
  have h₀ : (fit p (base p)).field.eval (a (base p))=0 := by rw [original,ha];exact w.zero
  have hv (x : ℝ) (hx : x∈Icc L R) :
      Tendsto (fun v => Δ (fit p v) (a v) x) (𝓝 (base p)) (𝓝 (Δ p m x)) := by
    have hc := (fixed_ray hs (hh x hx) h₀).tendsto
    rw [original,ha] at hc
    exact hc
  have hg : ContinuousAt (fun v => (fit p v).field.trace (a v)) (base p) := by
    have ht := hs.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hs' : (fit p (base p)).field.trace (a (base p))<0 := by rw [original,ha];exact w.sink
  have hu := w.li.trans w.ir
  filter_upwards [he,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ w.pos)),
    hg.eventually_mem (Iio_mem_nhds hs'),fixed_band hs hh h₀,
    (hv _ ⟨le_rfl,hu.le⟩).eventually (Iio_mem_nhds w.left),
    (hv _ ⟨w.li.le,w.ir.le⟩).eventually (Ioi_mem_nhds w.up),
    (hv _ ⟨hu.le,le_rfl⟩).eventually (Iio_mem_nhds w.right)] with v he hp ht hr h₁ h₂ h₃
  exact ⟨he,hp,ht,w.li,w.ir,hr,h₁,h₂,h₃⟩


end Beat

end Braid
end Chambers.Ascend.Dune
