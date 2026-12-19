import AscendDuneClear261
import AscendDuneRestrict261
import AscendShelfTwin261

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

structure Good (c : Params) : Prop extends Sun c where
  pure : Pure (model c)
  away : 0<c.β
  rear : ∃z:Plane,z.2<0 ∧ c.field.eval z=0
theorem Backing.good (h : Backing n b c m z) : Good c :=
  ⟨h.toSun,h.pure,h.toGlass.beta.2 h.back,z,h.low,h.other⟩
theorem Good.back (h : Good c) (hz : c.field.eval z=0) (hy : z.2<0) : c.field.trace z<0 :=
  Equal.cold h.toSun h.away h.pure hz hy
theorem Good.rest (h : Good c) (he : c.α=0) : Rest c := by
  have hy := h.pos.ne'
  have hf : c.R c.A=0 := neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (add_pos zero_lt_one h.pos).ne')
  have hv : c.xNull c.A= -c.t := by rw [c.xNull_eq];field_simp
  have hz : c.field.eval (vertex c)=0 := by rw [vertex,←hv,c.field_nullcline hy,hf];rfl
  exact ⟨h.toSun,he,h.away,(determinant ..).trans_gt (h.pure _ ((evalu ..).symm.trans hz))⟩
theorem Good.sheet (h : Good (param v)) (ht : v.2.2.2=0) : Rest (param v) := by
  apply h.rest
  rw [Params.α,height_eq h.range,Shelf.height_form,ht,neg_zero,zero_div]

theorem Good.near (h : Good (param v)) : ∀ᶠ w in 𝓝 v,Good (param w) := by
  have hq : 0<v.1.1 := h.left
  have hA : 0<v.2.1 := h.pos
  have ht : ContinuousAt (fun w => (param w).β) v := by
    simp only [Shelf.form,Params.β,Params.R,Params.xNull];fun_prop (disch:=positivity)
  obtain ⟨z,hz,he⟩ := h.rear
  have hh := solution h.pure ((evalu _ _).symm.trans he)
    (continuousAt_snd.snd.eventually_mem (Iio_mem_nhds hz))
  have hv := Shelf.works hq
  filter_upwards [h.toSun.near,hv.eventually (Shelf.pure_near h.pure h.toSun.infinity),
    ht.eventually_mem (Ioi_mem_nhds h.away),hv.eventually hh] with w hw hp hb hz
  obtain ⟨z,he,hz⟩ := hz
  exact ⟨hw,hp,hb,z,hz,(evalu ..).trans he⟩

def sign (b : Bool) : ℝ := if b then -1 else 1
theorem side_mul (s : ℝ) : side b s ↔ 0<s*sign b := by cases b <;> simp [side,sign]
theorem Good.rig (h : Good c) (hy : 0<m.2) (ht : (model c,m)∈Hopf.side (sign b) n) : Rig n b c := by
  obtain ⟨z,hz,he⟩ := h.rear
  exact ⟨m,z,⟨⟨h.toSun,ht.2.1,h.pure,hy,(evalu ..).trans ht.1.1,hz,he,ht.2.2⟩,
    (side_mul _).mpr (by rw [trace];exact ht.1.2),h.back he hz⟩⟩

theorem Good.heat (h : Good c) (hy : 0<m.2) (he : c.field.eval m=0) (hs : side b (c.R c.A)) :
    side b (c.field.trace m) := by
  obtain ⟨_,_,hr,_,ht⟩ := station h.toSun he
  rw [ht,Params.h]
  cases b
  · change 0<c.R c.A at hs
    have hv : c.A<m.2 := by
      rcases lt_trichotomy c.A m.2 with hh|hh|hh
      · exact hh
      · rw [hh,hr] at hs;exact (lt_irrefl _ hs).elim
      exact ((fall h.pure hy hh hr.le).not_ge hs.le).elim
    exact div_pos (mul_pos (sub_pos.mpr hv) (add_pos zero_lt_one hy)) hy
  change c.R c.A<0 at hs
  have hv : m.2<c.A := by
    rcases lt_trichotomy m.2 c.A with hh|hh|hh
    · exact hh
    · rw [←hh,hr] at hs;exact (lt_irrefl _ hs).elim
    exact ((fall h.pure h.pos hh hs.le).ne hr).elim
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hv) (add_pos zero_lt_one hy)) hy
end Chambers.Ascend.Dune
