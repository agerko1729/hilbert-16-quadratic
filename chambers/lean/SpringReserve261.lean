import SpringSlide261
import SpringContact261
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
def reserve (p:Raw) (M N:ℝ):=well p M/gate N p.B M
theorem Family.wind (h:Family p M N):gate N p.B M≠0:=mul_ne_zero h.law.nz (sub_ne_zero.mpr h.apart)
theorem Family.consumes (h:Family p M N) (t:ℝ):reserve (slide p N t) M N=reserve p M N-t:=by
  unfold reserve
  rw [free,show (slide p N t).B=p.B from rfl,sub_div,mul_div_cancel_right₀ _ h.wind]
theorem Family.pole (h:Family p M N) (hn:0<N):well p N≠0:=by
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · norm_num at hn
  rw [neutralp]
  intro he
  rcases hk with ⟨_,rfl,h⟩|⟨_,rfl,h⟩
  · simp [DoubleParams.V,he] at h
  simp [DoubleParams.U,he] at h
theorem Family.root (h:Family p M N) (he:vel p.make m=0):
    m.2≠0 ∧ m.1=eqX p m.2 ∧ well p m.2=0:=by
  have hu:=congrArg Prod.snd he
  simp [vel,hom,Raw.make] at hu
  have hv:m.2≠0:=by intro hx;rw [hx,mul_zero,add_zero] at hu;exact h.leading.2.2.ne' hu
  have hw:m.1=eqX p m.2:=(eq_div_iff hv).mpr (by linarith only [hu])
  refine ⟨hv,hw,?_⟩
  unfold well;rw [←hw,Prod.mk.eta,he];rfl
theorem Family.hopf (h:Family p M N) (he:vel p.make m=0) (hy:0<m.2) (ht:tr p.make m=0):
    m.2=M ∧ reserve p M N=0:=by
  rw [shift h.law hy he,gain,div_eq_zero_iff] at ht
  have hw:well p m.2=0:=(h.root he).2.2
  rcases mul_eq_zero.mp (ht.resolve_right hy.ne') with hm|hn
  · have hu:=sub_eq_zero.mp hm
    exact ⟨hu,by rw [reserve,←hu,hw,zero_div]⟩
  have hv:m.2=N:=sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left h.law.nz)
  exact (h.pole (hv ▸ hy) (hv ▸ hw)).elim
def Double (p:Raw) (m:Plane):=Corners.Loaded 2 p.make m ∧ 0<tr p.make m
theorem Double.view (h:Double p m):Open p m:=⟨h.1.pos,h.2,Surge.Loaded_good h.1⟩
theorem Family.supplies (h:Family p M N) (hd:Double p m):0<reserve p M N:=by
  have hs:=h
  rcases hs with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · have ht:0<b.field.trace m:=(field_trace (Rock.neg b).make m).symm ▸ hd.2
    obtain ⟨x,hx,_⟩:=changes hd.view.2.2 (horiz b) ht.ne' (congrArg Prod.snd hd.1.full) true
    have ha:=negative hb hd.view hx
    rw [reserve,neutraln,gate]
    simpa only [Rock.neg,one_mul,sub_neg_eq_add,add_comm,Params.α,neg_div,neg_lt_zero] using ha
  rcases sit hb hd.1 with ha|ha|ha
  · exact ((h.middle hb rfl hd.view.zero hd.1.pos hd.2).2.not_ge ha.1.le).elim
  · rcases hk with ⟨rfl,rfl,_⟩|⟨_,_,hv⟩
    · rw [reserve,neutralp,gate,show (Rock.pos b).B= -1 from rfl,neg_one_mul,neg_sub]
      exact ha.2.1
    exact (hv.not_ge ha.2.1.le).elim
  rcases hk with ⟨_,_,hv⟩|⟨rfl,rfl,_⟩
  · exact (hv.not_ge ha.2.2.1.le).elim
  rw [reserve,neutralp,gate,show (Rock.pos b).B= -1 from rfl,neg_one_mul,div_neg,←neg_div]
  exact ha.2.2.1
end Chambers.Rock.Spring