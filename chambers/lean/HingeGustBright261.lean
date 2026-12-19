import HingeGustCatch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

theorem core (ha:0<A) (hd:0<D):Open A 0 D (1/2):=by
  refine ⟨ha,?_,hd,by norm_num,?_⟩
  · simp [C];positivity
  simp [E];positivity
theorem thread (h:Open A B D W) (ht:t∈Icc 0 1):Open A (t*B) D (t*W+(1-t)/2):=by
  have ha:=h.pos
  have hp:=sub_nonneg.mpr ht.2
  have he:t+(1-t)=1:=by ring
  have hw:0<t*W+(1-t)/2:=by linarith only [mixed ht.1 hp he h.wide (by norm_num:0<(1/2:ℝ))]
  refine ⟨ha,?_,h.warm,hw,?_⟩
  · have hh:=mixed ht.1 hp he h.cut (core ha h.warm).cut
    unfold C at hh ⊢
    linarith only [hh,mul_nonneg (mul_nonneg ht.1 hp) (sq_nonneg B)]
  obtain ⟨r,s,hr,hs,hD,hA⟩:=roots ha D
  have eq(b w:ℝ):E A b D w=(w*r+b)*(w*s-b):=by rw [E,hD,hA];ring
  obtain ⟨hu,hv⟩:0<W*r+B ∧ 0<W*s-B:=(mul_pos_iff.mp ((eq B W) ▸ h.edge)).resolve_right (by
    rintro ⟨hh,hj⟩;linarith only [hh,hj,mul_pos h.wide (add_pos hr hs)])
  rw [eq];apply mul_pos
  · linarith only [mixed ht.1 hp he hu (half_pos hr)]
  linarith only [mixed ht.1 hp he hv (half_pos hs)]
theorem stay (h:Bright) {V:ℝ→Vec} (hc:Continuous V) (hv:∀t∈Icc 0 1,V t∈City)
    (hs:s∈Icc 0 1) (ht:t∈Icc 0 1) (hp:V s∈Bad):V t∈Bad:=by
  by_contra! hn
  have hp':V t∈(closure Bad)ᶜ:=fun hi=>hn (catches h (hv _ ht) hi)
  have he:V '' Icc 0 1 ⊆ Bad ∪ (closure Bad)ᶜ:=by
    rintro _ ⟨u,hu,rfl⟩
    by_cases hi:V u∈closure Bad
    · exact .inl (catches h (hv _ hu) hi)
    exact .inr hi
  obtain ⟨z,_,ha,hb⟩:=(isPreconnected_Icc.image V hc.continuousOn) _ _ open_bad isClosed_closure.isOpen_compl he
    ⟨_,⟨s,hs,rfl⟩,hp⟩ ⟨_,⟨t,ht,rfl⟩,hp'⟩
  exact hb (subset_closure ha)
theorem middle (h:Bright) (hl:Open A B D W):(A,B,D,W)∈Bad ↔ (A,0,D,1/2)∈Bad:=by
  let V:ℝ→Vec:=fun t=>(A,t*B,D,t*W+(1-t)/2)
  have ho(t:ℝ) (ht:t∈Icc 0 1):V t∈City:=land.mpr (thread hl ht)
  have hc:Continuous V:=by unfold V;fun_prop
  have h₀:V 0=(A,0,D,1/2):=by simp [V]
  have h₁:V 1=(A,B,D,W):=by simp [V]
  rw [←h₁,←h₀]
  exact ⟨stay h hc ho ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩,
    stay h hc ho ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩⟩
theorem gleam (h:Bright):Glow:=by
  intro A B D W hf _
  by_contra! hn
  have hl:=land.mp hf.1
  have hp:((A,0,D,1/2):Vec)∈Bad:=(middle h hl).mp ⟨hf,hn⟩
  let V:ℝ→Vec:=fun t=>(t*A+(1-t),0,t*D+(1-t)/10,1/2)
  have hc:Continuous V:=by unfold V;fun_prop
  have hv(t:ℝ) (ht:t∈Icc 0 1):V t∈City:=by
    have he:t+(1-t)=1:=by ring
    have ha:=mixed ht.1 (sub_nonneg.mpr ht.2) he hl.pos zero_lt_one
    have hd:=mixed ht.1 (sub_nonneg.mpr ht.2) he hl.warm (by norm_num:0<(1/10:ℝ))
    change Land (F (t*A+(1-t)) 0 (t*D+(1-t)/10) (1/2))
    exact land.mpr (core (by linarith only [ha]) (by linarith only [hd]))
  have hj:V 1∈Bad:=by simpa [V] using hp
  have hw:=stay h hc hv (s:=1) (t:=0) ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ hj
  have hz:Open 1 (1/4) (1/10) (4/5):=by constructor <;>norm_num [C,E]
  have hh:=bad_pos ((middle h hz).mpr (by simpa [V] using hw))
  norm_num [power,Gust.d,first,T] at hh
theorem reserve (h:Bright):Last.tally 2 1 3≤3:=close (gleam h)

end Ore

end Chambers.Hinge
