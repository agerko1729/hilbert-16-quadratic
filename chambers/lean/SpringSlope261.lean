import SpringTide261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Basin.Vale.Scalar (air air_pos channel channel_D stream_up)
open Tests (chart)
open FourCycles.Perko.Chart (scaled scaled_velocity periodic_energy y_velocity)
variable {L:Loop (chart p).field}
theorem slope (hy:y≠0):HasDerivAt (well p) (-det p.make (eqX p y,y)/y) y:=by
  have b:=hasDerivAt_id' y
  have a:=(hasDerivAt_const y (-p.g)).fun_div b hy
  have hv:=((((a.const_mul p.d).const_add p.j).add (b.const_mul p.e)).add
    ((a.pow 2).const_mul p.q)).add ((a.const_mul p.B).mul b)
  have h:=hv.add ((b.pow 2).const_mul p.C)
  convert! h using 1
  · ext u
    simp [well,vel,hom,Raw.make,eqX]
  simp [det,Raw.make,eqX];field_simp;ring
theorem saddle_slope (h:Family p M N) (he:vel p.make m=0) (hy:0<m.2) (hd:det p.make m<0):
    ∀ᶠy in 𝓝 m.2, (y<m.2→well p y<0) ∧ (m.2<y→0<well p y):=by
  have hs:0<deriv (well p) m.2:=by
    rw [(slope hy.ne').deriv,←(h.root he).2.1,Prod.mk.eta]
    exact div_pos (neg_pos.mpr hd) hy
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hs (h.root he).2.2] with y ha
  exact ⟨fun hb=>sign_eq_neg_one_iff.mp (ha.trans (sign_neg (sub_neg.mpr hb))),
    fun hb=>sign_eq_one_iff.mp (ha.trans (sign_pos (sub_pos.mpr hb)))⟩
theorem varying (p:Raw) (N y:ℝ):Continuous (fun t=>well (slide p N t) y):=by simp only [free];fun_prop
theorem gate_cross {B:ℝ} (a:inside M N x) (hb:B≠0):0<gate N B x*gate N B M:=overlap a hb left_mem_uIcc
theorem between (a:inside M N x) (b:inside M N y) (h:s∈Icc x y):inside M N s:=by
  refine ⟨a.1.trans_le h.1,?_⟩
  rcases le_total 0 (M-N) with hh|hh
  · exact a.2.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_right h.1 N) hh)
  exact b.2.trans_le (mul_le_mul_of_nonpos_right (sub_le_sub_right h.2 N) hh)
theorem Family.center (h:Family p M N) (he:vel p.make m=0) (hy:0<m.2) (ht:0<tr p.make m):
    inside M N m.2:=by
  have hh:=h
  rcases hh with ⟨b,hB,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · exact ⟨hy,mul_pos (by linarith only [hy]) (by linarith only [hB.pos])⟩
  have ha:=h.middle hb rfl he hy ht
  rcases hk with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨hy,mul_pos_of_neg_of_neg (sub_neg.mpr ha.2) (sub_neg.mpr hb.hp.1)⟩
  exact ⟨hy,mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr hb.hp.1)⟩
theorem Family.active (h:Family p M N):inside M N M:=⟨h.law.pos,mul_self_pos.mpr (sub_ne_zero.mpr h.apart)⟩
end Chambers.Rock.Spring