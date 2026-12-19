import SpringFrame261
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
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
theorem cut_neg {a b:ℝ} (h:0<b):a/b<0 ↔ a<0:=by rw [div_lt_iff₀ h,zero_mul]
theorem leftPole (h:Family p M N) (ht:M<N):0<well p N:=by
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · linarith only [hb.pos,ht]
  rw [neutralp]
  rcases hk with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact neg_neg_iff_pos.mp ((cut_neg (sub_pos.mpr ht)).mp h)
  exact (ht.not_ge hb.hp.1.le).elim
theorem rightPole (h:Family p M N) (ht:N<M) (hn:0<N):well p N<0:=by
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · norm_num at hn
  rw [neutralp]
  rcases hk with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact (ht.not_ge hb.hp.1.le).elim
  exact (cut_neg (sub_pos.mpr ht)).mp h
include h hr in
theorem noHit (hy:0<y) (hw:well p y=0) (hl:0≤stripe p r y)
    (hi:inside M N y) (hd:0<(y-M)*gate N p.B M):False:=by
  let z:=base p y
  have hz:vel p.make z=0:=by rw [vertical hy,hw];rfl
  have ha:z≠m:=by
    intro he
    have hv:y=M:=(congrArg Prod.snd he).trans h.seat
    rw [hv,sub_self,zero_mul] at hd
    exact lt_irrefl _ hd
  have he:0<tr p.make z:=by rw [shift h.family.law hy hz];exact (h.family.zone hi).mpr hd
  rw [stripe_eq hy] at hl
  exact h.blocked hr ⟨hz,h.room.others hz ha,he,hy,nonneg_of_mul_nonneg_right hl hy⟩
theorem inside_up (h:Family p M N) (hy:M<y) (hk:M<N → y<N):inside M N y:=by
  refine ⟨h.law.pos.trans hy,?_⟩
  rcases h.apart.lt_or_gt with hv|hv
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hk hv)) (sub_neg.mpr hv)
  exact mul_pos (sub_pos.mpr (hv.trans hy)) (sub_pos.mpr hv)
theorem inside_dn (h:Family p M N) (hy:y<M) (hu:0<y) (hk:N<M → N<y):inside M N y:=by
  refine ⟨hu,?_⟩
  rcases h.apart.lt_or_gt with hv|hv
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans hv)) (sub_neg.mpr hv)
  exact mul_pos (sub_pos.mpr (hk hv)) (sub_pos.mpr hv)
end Slope
end Chambers.Rock.Spring