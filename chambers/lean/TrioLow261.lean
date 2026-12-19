/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendSectors261
import FourCycles.NegativeRoots
/-! The oblique test for a sink with two or more cycles. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}

theorem down (hy : 0<m.2) (he : p.field.eval m=0) (hn : 2≤(p.field.nest m).encard) :
    ∃ x, Cross p m x ∧ deriv (rayReturn p.field m) x≤1:=by
  have hn': ¬ (hits p.field m).encard≤1:=fun h=>by
    have hi:=(hn.trans (nest_hits p m)).trans h
    norm_num at hi
  rw [encard_le_one_iff] at hn'
  push Not at hn'
  obtain ⟨y,z,ha,hb,hne⟩:=hn'
  have h : ∃i j, i<j ∧ i∈hits p.field m ∧ j∈hits p.field m:=by
    rcases hne.lt_or_gt with hh|hh
    · exact ⟨_,_,hh,ha,hb⟩
    exact ⟨_,_,hh,hb,ha⟩
  obtain ⟨i,j,hij,hi,hj⟩:=h
  have t: Cross p m j:=⟨he,hy,hj.1,sub_eq_zero.mp hj.2⟩
  have hu := disk_return t.periodic t.surrounds he (horiz p) t.ray.pos t.launch_mem
  have hr (x : ℝ) (hx : x∈Icc i j) := hu x ⟨hi.1.pos.trans_le hx.1,hx.2⟩
  have hf : ∀ x∈Icc i j, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hr x hx).regular he).1.sub analyticAt_id
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false hij hf ⟨hi.2.ge,hj.2.le⟩
  change deriv (Confinement.delta p.field m) x≤0 at hdx
  rw [delta_eq (hr x hx) he] at hdx
  exact ⟨x,⟨he,hy,hr x hx,sub_eq_zero.mp hzx⟩,sub_nonpos.mp hdx⟩

def many (v:Raw) (m:Plane):Prop:=0<m.2 ∧ vel v.make m=0 ∧ tr v.make m<0 ∧ 2≤(sizes v.make m).2
theorem limitLow {v:Raw} (hf:many v m) (hb:0<v.B) (hq:v.q< -(1/2))
    (he:v.q≠ -1) (ht:0<(Tests.chart v).score):0≤v.g:=by
  by_contra! hg
  have hp : 1+2*v.q < 0 := by linarith
  have hk : 0 < 1-v.q := by linarith
  obtain ⟨w⟩ := Tests.roots (p:=v) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hb hp) hg)
  have hA : 0 < w.params.A := div_pos w.hr w.hs
  have hreg : w.params.saddleRange := ⟨hA,hk.ne',show v.q ≠ 0 by linarith,hp.ne⟩
  have hscore : w.params.θ*(v.B^2*((1-v.q)*(1+2*v.q)^2)) = (Tests.chart v).score := by
    dsimp only [Params.θ,Params.k,Perko.Chart.Roots.params,Perko.Chart.score,Tests.chart]
    have hv : 1+v.q*2 ≠ 0 := by linarith
    field_simp
  have hθ : 0 < w.params.θ := pos_of_mul_pos_left (ht.trans_eq hscore.symm) (by positivity)
  obtain ⟨hy,h₀,hs,hn⟩:=hf
  have hz : vel (model w.params) (w.change.map m)=0 := by
    rw [←mat,(push_model w).forward,vel,smul_hom,show hom v.make m 1=0 from h₀,smul_zero,Affine.act_zero]
  have hs' := (Affine.sizes_scale w.change.nz v.make m).trans ((push_model w).sizes_eq m)
  rw [mat] at hs'
  rw [hs'] at hn
  rw [←field_trace,Tests.spec] at hs
  have ht' : w.params.field.trace (w.change.map m)<0 := by
    rw [w.trace];exact div_neg_of_neg_of_pos hs (mul_pos hb w.hs)
  have hy':=Tests.Roots.mot w hy
  have hh:2≤(w.params.field.nest (w.change.map m)).encard:=by simpa only [sizes,model_field] using hn
  have hm:w.change.map m∈w.params.field.marks:=by
    change (w.params.field.nest _).Nonempty
    by_contra! h
    rw [h,encard_empty] at hh
    norm_num at hh
  obtain ⟨x,u,hx⟩:=down hy' ((evalu _ _).trans hz) hh
  rcases Params.sign_of_upper_mark hreg hy' hm with ha|ha|ha
  · exact hq.not_ge (ChamberNegative.sink_single hA (show v.q<0 by linarith) he hp.ne
      ha.2 hθ.le u.zero u.pos u.ray.pos u.hit hx).1.le
  · exact ht'.ne ha.1
  exact ht'.not_gt ha.1
end Chambers.Trident