import AscendDuneSinkWeak261
import AscendDuneCurve261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

theorem beside (hr : Cross c m y) (hs : 0<deriv (Δ c m) y) (hx : x<y) :
    ∃L R,0<L ∧ x<L ∧ L<y ∧ y<R ∧ Duets.Stem c m R ∧ Δ c m L<0 ∧ 0<Δ c m R := by
  have hh : Δ c m y=0 := sub_eq_zero.mpr hr.fix
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos hs hh
  obtain ⟨R,hR,hS⟩ := Duets.longer hr
  obtain ⟨u,hu,h₁⟩ := ((show ∀ᶠ t in 𝓝[<] y,t∈Ioo (max 0 x) y from Ioo_mem_nhdsLT (max_lt hr.ray.pos hx)).and
     (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r,h₀,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] y,t∈Ioo y R from Ioo_mem_nhdsGT hR).and
     (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,r,(le_max_left _ _).trans_lt hu.1,(le_max_right _ _).trans_lt hu.1,hu.2,h₀.1,
    fun t he=>hS t ⟨he.1,he.2.trans h₀.2.le⟩,sign_eq_neg_one_iff.mp (h₁.trans (sign_neg (sub_neg.mpr hu.2))),
    sign_eq_one_iff.mp (h₂.trans (sign_pos (sub_pos.mpr h₀.1)))⟩

theorem ascender {a : Shelf.Site→Plane} (h : Sun (param v)) (ha : AnalyticAt ℝ a v)
    (hr : Cross (param v) (a v) y) (hs : 0<deriv (Δ (param v) (a v)) y) (hx : x<y) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → ∃t,x<t ∧ Cross (param w) (a w) t ∧
      0≤deriv (Δ (param w) (a w)) t := by
  obtain ⟨L,R,hL,hl,hu,hv,hS,h₁,h₂⟩ := beside hr hs hx
  filter_upwards [Shelf.fixed_band h.left ha (hS.part hL) hr.zero,
    (Shelf.fixed_ray h.left ha (hS L ⟨hL,(hu.trans hv).le⟩) hr.zero).eventually_mem (Iio_mem_nhds h₁),
    (Shelf.fixed_ray h.left ha (hS R ⟨hr.ray.pos.trans hv,le_rfl⟩) hr.zero).eventually_mem (Ioi_mem_nhds h₂),
    ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds hr.pos)] with w hw ha hb hc he
  obtain ⟨t,ht,hf,hg⟩ := find_cross true (f:=Δ (param w) (a w)) (hu.trans hv)
    (fun t ht=>((hw _ ht).regular he).1.sub analyticAt_id) ⟨ha.le,hb.le⟩
  exact ⟨t,hl.trans_le ht.1,⟨he,hc,hw _ ht,sub_eq_zero.mp hf⟩,hg⟩

def plus : Drive := ⟨0,0,1⟩
theorem plus_lift (h : v.2.2.2=0) (t : ℝ) : plus.shift (param v) t=param (Sheet.lift v t) := by
  unfold plus Drive.shift Shelf.form Sheet.lift
  simp only [mul_zero,mul_one,add_zero,h]
theorem lift_A (v : Shelf.Site) : AnalyticAt ℝ (Sheet.lift v) 0 := by
  unfold Sheet.lift;exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))

theorem no_inner (h : Good (param v)) (hv : v.2.2.2=0) (ht : (param v).θ<0)
    (hx : Cross (param v) m x) (hy : Cross (param v) m y) (hxy : x<y)
    (hd : 0<deriv (Δ (param v) m) y) (hr : FourCycles.One.Stable.Neutral (param v)) : deriv (Δ (param v) m) x≠0 := by
  intro hn
  obtain ⟨r,hxr,hry⟩ := exists_between hxy
  have h₀ := (evalu ..).symm.trans hx.zero
  obtain ⟨a,ha,hs,hz,_⟩ := Shelf.branch h.left hx.pos hx.zero ((determinant ..).trans_gt (h.pure _ h₀))
  have hL : Sheet.lift v 0=v := by simp [Sheet.lift,←hv]
  let A:=a ∘ Sheet.lift v
  have hA : A 0=m := by simp [A,hL,ha]
  have hh : AnalyticAt ℝ A 0 := (hL.symm ▸ hs).comp (lift_A v)
  have hm : ∀ᶠ t in 𝓝 (0:ℝ),(plus.shift (param v) t).field.eval (A t)=0 := by
    simpa only [plus_lift hv,A,Function.comp_apply] using (Sheet.lift_reg hv).eventually hz
  have hX : Cross (plus.shift (param v) 0) (A 0) x := by rw [Drive.zero,hA];exact hx
  have h₁ := ChamberInputs.DriveTest.split_returns h.range h.left (g:=plus)
    (by intro t _;simp [plus,Drive.eval]) hh hm hX (by rw [Drive.zero,hA];exact hr _ _ hx)
    (show x∈Ioo 0 r from ⟨hx.ray.pos,hxr⟩)
  have h₂ := ascender h.toSun hs (ha.symm ▸ hy) (ha.symm ▸ hd) hry
  have h₃ := (Sheet.lift_reg hv).eventually (hz.and (h.near.and h₂))
  obtain ⟨t,⟨u,w,hu,hw,hu',hw',_,_,huw⟩,⟨he,hk,hi⟩,hp⟩ :=
    (h₁.and ((h₃.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  obtain ⟨s,hs,he',hi⟩ := hi he
  rw [Drive.zero,hA] at huw
  rw [Duets.D,delta_eq hx.ray hx.zero] at hn
  rw [plus_lift hv] at hu' hw'
  have hR : 0<(param (Sheet.lift v t)).R (param (Sheet.lift v t)).A := by rw [height_eq hk.range,Shelf.height_form];exact hp
  have hh : 0<(param (Sheet.lift v t)).field.trace (a (Sheet.lift v t)) := hk.heat (b:=false) he'.pos he hR
  let S : Stack (param (Sheet.lift v t)) (a (Sheet.lift v t)) :=
    ⟨u,w,s,huw (sub_eq_zero.mp hn),hw.2.trans hs,hu',hw',he',hh.ne'⟩
  exact (S.larger_slopes (hk.toSun.large ht) hk.away.le).2.2.not_ge hi
end Chambers.Ascend.Dune
