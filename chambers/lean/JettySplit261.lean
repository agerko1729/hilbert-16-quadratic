import JettyInfo261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move outer Splits)
variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
theorem tracks {L:Way a c j} (h:Turn L) (hd:Info v a c) (hj:j^2=1) :
    ∀ᶠ w in 𝓝 v,Nonempty (Rail w (a w) j (h.height w)):=by
  have hc:Continuous (fun w:Site=>(decode w).A):=continuous_snd.fst
  have hy:0<h.height v:=by rw [h.value];exact sub_pos.mpr c.positive
  have hy':h.height v<(decode v).A:=by rw [h.value];exact sub_lt_self _ c.bottom
  have hh:(decode v).A<(a v).2:=by rw [←hd.high];exact lt_add_of_pos_right _ c.top
  have ht:=h.analytic.continuousAt
  filter_upwards [h.flow,L.solve,L.converges,ht.eventually_const_lt hy,ht.eventually_lt hc.continuousAt hy',
    hc.continuousAt.eventually_lt hd.smooth.continuousAt.snd hh] with w hf hs hl hpos hlo hhi
  let z:=fun t:ℝ=>L.g (w,t+h.time w)
  have hn:j≠0:=by intro e;norm_num [e] at hj
  have he: (vel (j • F w) (z 0)).2=0:=by simpa [vert,z] using hf.2.1
  rw [scaled] at he
  have hk: ((decode w).field.eval (z 0)).2=0:=(mul_eq_zero.mp he).resolve_left hn
  have hh : (z 0).2=h.height w:=by simp [z,Turn.height]
  have heq:z 0=((decode w).xNull (h.height w),h.height w):=by
    apply ChamberHomoclinic.agree (p:=decode w) (y:=((decode w).xNull (h.height w),h.height w)) (hh.trans_ne hpos.ne') hh
    rw [hk,Params.field_nullcline _ hpos.ne']
  have hh':Tendsto (fun t:ℝ=>t+h.time w) atBot atBot:=tendsto_atBot_add_const_right _ _ tendsto_id
  refine ⟨⟨hj,hpos,hlo,hhi,z,heq,hl.comp hh',?_,?_⟩⟩
  · intro t ht
    have hx: t+h.time w<L.δ:=lt_of_le_of_lt (add_le_of_nonpos_left ht) hf.1
    have ho:=(hs _ hx).2.scomp t ((hasDerivAt_id' t).add_const (h.time w))
    rw [one_smul] at ho
    exact ho
  exact fun t ht=>hf.2.2 _ (add_lt_of_neg_left _ ht)


structure Split (v:Site) (c:Knot v) where
  a:Site→Plane
  info:Info v a c
  left:Way a c (-1)
  right:Way a c 1
  law:Splits c
namespace Split
variable (s:Split v c)
def gap (w:Site):=s.left.height w-s.right.height w
theorem analytic:AnalyticAt ℝ s.gap v:=s.left.analytic.sub s.right.analytic
theorem zero:s.gap v=0:=by simp [gap,s.left.zero,s.right.zero,ride]
theorem derivative (X:Column):HasDerivAt (s.gap ∘ walk v X) (outer c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(s.law X _ _ (bounded s.left X hj hm h₁) (bounded s.right X hk hn h₂)).2.2
    (hit s.left X hj hm) (hit s.right X hk hn)
  simpa only [read_height,gap,comp_def] using hh
theorem measure (X:Column):fderiv ℝ s.gap v (vector X)=outer c X:=
  (s.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).unique
    (s.derivative X)
end Split

end Chambers.Sct.Jump.Wire.Flex