import HingePierSave261
import HingePierBottom261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}

theorem seated (h:LeastSide b) (hm:0<m.2) (he:vel (model b) m=0) (ht:tr (model b) m=0):
    m=vertex b ∧ b.R b.A=0:=by
  have hh:b.field.eval m=0:=(field_eval (model b) m).trans he
  have hv:=Params.nullcline_of_mark hm hh
  have hz:b.field.trace m=0:=(field_trace (model b) m).trans ht
  rw [hv,b.trace_nullcline hm.ne' h.hp.2.2.2,Params.h,div_eq_zero_iff,mul_eq_zero] at hz
  have hy:m.2=b.A:=sub_eq_zero.mp ((hz.resolve_right hm.ne').resolve_right (add_pos zero_lt_one hm).ne')
  rw [hy] at hv
  rw [hv,b.field_nullcline h.pos.ne'] at hh
  refine ⟨hv.trans ?_,congrArg Prod.fst hh⟩
  rw [Params.xNull_eq,vertex];congr 1;field_simp [h.pos.ne']
def landfall (b:Params) (y:ℝ):Base:=(b.A,b.e,b.j-b.R y)
def sea (b:Params) (y:ℝ):Plane:=(b.xNull y,y)
theorem sea_eq (h:LeastSide b):sea b b.A=vertex b:=by
  simp [sea,vertex,Params.xNull_eq,neg_div,h.pos.ne']
theorem arrival (h:LeastSide b) (hz:b.R b.A=0):
    Tendsto (landfall b) (𝓝 b.A) (𝓝 (Ascend.base b)) ∧
    Tendsto (sea b) (𝓝 b.A) (𝓝 (vertex b)):=by
  have hn:=h.pos.ne'
  have hc:ContinuousAt (sea b) b.A:=by unfold sea;simp only [Params.xNull_eq];fun_prop (disch:=assumption)
  have hd:ContinuousAt (landfall b) b.A:=by unfold landfall Params.R;simp only [Params.xNull_eq];fun_prop (disch:=assumption)
  exact ⟨by simpa only [landfall,hz,sub_zero,Ascend.base] using hd.tendsto, by rw [←sea_eq h];exact hc⟩
theorem invest (h:LeastSide b) (hy:0<y):LeastSide (fit b (landfall b y)) ∧
    vel (model (fit b (landfall b y))) (sea b y)=0 ∧ tr (model (fit b (landfall b y))) (sea b y)=b.h y:=by
  let p:=fit b (landfall b y)
  have ha:LeastSide p:=⟨h.pos,h.left,h.right,h.theta⟩
  have hp:p.R y=0:=by unfold Params.R;change b.q*b.xNull y^2+(1-b.A+y)*b.xNull y+b.C*y^2+b.e*y+(b.j-b.R y)=0;unfold Params.R;ring
  have hz:p.field.eval (p.xNull y,y)=0:=by rw [p.field_nullcline hy.ne',hp];rfl
  exact ⟨ha,(field_eval (model p) _).symm.trans hz,(field_trace (model p) _).symm.trans (p.trace_nullcline hy.ne' ha.hp.2.2.2)⟩
theorem marked (h:LeastSide b) (hz:b.R b.A=0) (hh:Credit (model b) (vertex b) 2 1):Mark b:=by
  obtain ⟨hr,hs⟩:=arrival h hz
  have hv:Tendsto (fun y=>(model (fit b (landfall b y)),sea b y)) (𝓝 b.A) (𝓝 (model b,vertex b)):=
    (((Ascend.fit_cont b).tendsto _).comp hr).prodMk_nhds hs
  have hc:Ascend.base b∈closure {v|Area (fit b v)}:=by
    apply mem_closure_of_tendsto (hr.mono_left (show 𝓝[<] b.A≤𝓝 b.A from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT h.pos,(hv.eventually hh).filter_mono nhdsWithin_le_nhds] with y hy hk
    obtain ⟨ha,he,ht⟩:=invest h hy.1
    have hn:=ht.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) (add_pos zero_lt_one hy.1)) hy.1)
    exact Ascend.Basin.negative (limits ha (m:=sea b y) hy.1 ((field_trace ..).trans_lt hn) (hk he (by rwa [mul_one])))
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp hc
  have hi:Ascend.Basin.Index b:=by
    obtain ⟨hl,hr,hn,hf,ht⟩:=(hv 0).toIndex
    exact ⟨hl,hr,hn,hf,ht⟩
  exact ⟨Area.survives hi ht hv,by simp [Params.α,hz]⟩

end Pier

end Chambers.Hinge
