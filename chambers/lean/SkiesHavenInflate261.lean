import SkiesHavenFour261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
open Chart Wheel
def inflate (m:Plane):Plane:=(v.T*m.1,v.s*m.2)
def rise (m:Plane):=v.back p (v.inflate m)
def rf:=(v.invert p).make
variable {p}
theorem scaled (hf:v.fit p) (ha:0<p.A) (m:Plane):(v.normalize p hf ha).change.map (v.inflate m)=m:=by
  rw [scaled_image]
  change (v.T*m.1/v.T,v.s*m.2/v.s)=m
  rw [mul_div_cancel_left₀ _ v.clock.ne,mul_div_cancel_left₀ _ v.hs.ne']
theorem direct_map (hl:v.L p≠0) (m:Plane):v.map p (v.rise p m)=v.inflate m:=v.map_back p hl _
theorem zero_rise (hf:v.fit p) (ha:0<p.A) (hl:v.L p≠0) {m:Plane} (he:p.field.eval m=0):vel (v.rf p) (v.rise p m)=0:=by
  let u:=v.normalize p hf ha
  let w:=v.posture p hl
  apply (frame_zeros w _).mp
  change vel (v.raw p).make (v.map p (v.rise p m))=0
  rw [v.direct_map hl,←field_eval,Tests.spec]
  have hj:u.params.field.eval (u.change.map (v.inflate m))=0:=by rw [v.scaled hf ha,v.exact_model p hf ha];exact he
  have ht:=u.change.symm.equilibrium hj
  change (Tests.chart (v.raw p)).field.eval (u.change.map.symm (u.change.map (v.inflate m)))=0 at ht
  simpa only [Homeomorph.symm_apply_apply] using ht
theorem eigen (hf:v.fit p) (ha:0<p.A) (hl:v.L p≠0) (m:Plane):
    tr (v.rf p) (v.rise p m)=p.field.trace m*v.T ∧ det (v.rf p) (v.rise p m)=p.field.det m*v.T^2:=by
  let u:=v.normalize p hf ha
  obtain ⟨ht,hd⟩:=(v.posture p hl).eigenvalues (v.rise p m)
  change tr _ (v.map p (v.rise p m))=tr (v.rf p) _ at ht
  change det _ (v.map p (v.rise p m))=det (v.rf p) _ at hd
  rw [v.direct_map hl] at ht hd
  have he:=u.trace (v.inflate m)
  rw [v.scaled hf ha,v.exact_model p hf ha,←Tests.spec,field_trace,ht] at he
  have hh:=scaled_det u (v.inflate m)
  rw [v.scaled hf ha,v.exact_model p hf ha,raw_value,←field_det,hd] at hh
  exact ⟨((eq_div_iff v.clock.ne).mp he).symm,((eq_div_iff (pow_ne_zero 2 v.clock.ne)).mp hh).symm⟩
theorem form (hl:0<v.L p):Form (v.rf p):=by
  have hj:0<v.j p:=by
    unfold j z;linarith only [mul_lt_mul_of_pos_right v.narrow hl]
  refine ⟨?_,.inr ⟨v.k,mul_neg_of_neg_of_pos (neg_neg_of_pos hj) (mul_pos v.tilt hl)⟩⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem key_one (p:Params):v.rf p 6=1:=rfl
end Deck
end Chambers.Skies.Median.Haven