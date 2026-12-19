import PorticoCrown261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
open Data (one two)
open Sprig (axis)
def vector (u:Data):=motion (a u) (b u) (heat u)
def row (u:Data) (s l:ℝ):=s • two u (right u) (hot u)+l • one (hot u)
def aim (u:Data) (s l:ℝ):=vector u+row u s l
def car (u:Data) (s l:ℝ):=foundation (a u) (b u) (heat u)+pose (Data.torsion u (row u s l) s) s
lemma base:Sprig.Stem (car u s l):=(Sprig.corner.add Sprig.pose).add Sprig.pose
lemma pole (h:Tower u):vel (model u) (rock u)=0 ∧ 0<tr (model u) (rock u):=by
  obtain ⟨hi,hq⟩:=station h
  exact ⟨Data.stationary hi hq.ne', Data.trace.symm ▸ one_div_pos.mpr hq⟩
lemma centered:axis (hot u) (rock u)=0:=by unfold rock axis Data.knot;ring
lemma select (h:Tower u):
    Sprig.Axis (car u s l) (model u,Data.delta (aim u s l),rock u) (hot u) (right u) (s*a u) l:=by
  refine ⟨centered,fun p=>?_⟩
  have hc:flux (model u) (Data.delta (vector u)) (foundation (a u) (b u) (heat u)) p=0:=by
    have he:=identity (A:=a u) (B:=b u) (W:=heat u) (p:=p)
    rw [←fix',force h.flat] at he;exact he
  change flux (model u) (Data.delta (aim u s l)) (car u s l) p=_
  rw [aim,car,add_flux smooth_foundation Data.pose_D,hc,zero_add,Data.formula]
  simp [row,Data.cost,one,two,Sprig.core,axis,a,b,c,d];ring
lemma axis_rock (h:Tower u) (hp:axis (hot u) p=0):
    axis (hot u) (vel (model u) p)=((1+(hot u)^2)*P u (hot u))*p.2*(p.2-(rock u).2):=by
  obtain ⟨hi,hp'⟩:=station h
  rw [rock,Data.knot]
  have ht:axis (hot u) (vel (model u) p)= -(1+(hot u)^2)*p.2+(P u (hot u)-hot u*R u (hot u))*p.2^2:=by
    have he:p.1=hot u*p.2:=sub_eq_zero.mp hp
    simp [axis,vel,hom,model,P,R,he];ring
  rw [ht,show R u (hot u)= -hot u*P u (hot u) by unfold H at hi;linarith only [hi]]
  dsimp only;field_simp;ring
def Strong (u z:Data):=∀ᶠc:Coeff×Coeff in 𝓝 (model u,Data.delta z),Hinge.Pier.Yard c.1 0→Draft c.1 c.2→¬circuit c.1
theorem strong (h:Tower u) (hs:0<s) (hl:0<l):Strong u (aim u s l):=by
  obtain ⟨r,hr,hf⟩:=fenced h
  obtain ⟨hz,ht⟩:=pole h
  let k:=Data.delta (aim u s l)
  have hp:0<(1+(hot u)^2)*P u (hot u):=mul_pos (by positivity) (station h).2
  have hh:=Sprig.near base (select (s:=s) (l:=l) h) (mul_pos hs h.up) hl hp.ne'
    (fun _ hh=>axis_rock h hh) hr ((Data.home h.base).simple _ hz) hz ht.ne'
  let L:=fun c:(Coeff×Coeff)×Plane=>(c.1.1,c.1.2,c.2)
  have hc:Continuous L:=by unfold L;fun_prop
  have hg:∀ᶠc:(Coeff×Coeff)×Plane in 𝓝 ((model u,k),rock u),
      vel c.1.1 c.2=0→∃W,Sprig.Stem W ∧ W c.2=0 ∧ ∀p,r≤‖p‖→p≠c.2→0<flux c.1.1 c.1.2 W p:=by
    have hh':=(hc.tendsto ((model u,k),rock u)).eventually hh;exact hh'
  rw [nhds_prod_eq] at hg
  obtain ⟨P,hP,V,hV,hv⟩:=eventually_prod_iff.mp hg
  have he:∀ᶠg in 𝓝 (model u),vel g 0=0→∀p,vel g p=0→p≠0→Hinge.Aligned g p→V p:=converge h hV
  filter_upwards [hP,(continuous_fst.tendsto _).eventually (he.and ((rope h).and hf))] with c hc hh hy hd he
  obtain ⟨N⟩:=network_of_circuit he
  have ht:=hy.1
  have hi:=N.interior ht.inf (by rw [ht.low];norm_num)
  obtain ⟨p,K,ha,hb,hk,hq⟩:=hugged hi ht.simple ht.inf ht.zero ht.det
  have hn:=ht.unique ha (focus_index hb).le
  subst p
  have hg:=hk.guard ⟨ht.zero,yard_dir hy⟩ ht.det
  have hn:Separate c.1 K:=fun G hG=>(support_separate hi G hG).mono_left hq
  obtain ⟨p,hp,hp'⟩:=hg.knot hn
  have fair (q:Plane) (hm:q∈K):Hinge.Aligned c.1 q:=hh.2.1.aligned hg hi hq hm
  have unique (q:Plane) (hm:q∈K) (hz:vel c.1 q=0):q=p:=by
    by_contra hn
    have h₁:=(fair p hp.1).fair ht (yard_dir hy) hp' (hg.nonzero hp.1) q hz hn (hg.nonzero hm)
    have h₂:=(fair q hm).fair ht (yard_dir hy) hz (hg.nonzero hm) p hp' (Ne.symm hn) (hg.nonzero hp.1)
    linarith only [h₁,h₂,Hinge.flip hz hp']
  obtain ⟨W,hW,ha,hb⟩:=hv hc (hh.1 ht.zero p hp' (hg.nonzero hp.1) (fair p hp.1)) hp'
  refine hd.charge (Z:=W) hg ht ⟨hW.poly,hW.smooth,?_,?_,?_⟩ hp hp'
  · intro q hm
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt (hh.2.2 N hi q (hq hm.1))] with v hv
    rcases eq_or_ne v p with rfl|hn
    · simp [flux,hp',ha,wedge]
    exact (hb v hv.le hn).le
  · apply (finite_singleton p).subset
    rintro q ⟨hq',he⟩;by_contra hn
    exact (hb q (hh.2.2 N hi q (hq hq'.1)).le hn).ne' he
  exact fun q hm hz=>by rw [unique q hm.1 hz,ha]
end Hill
end Chambers.Portico
