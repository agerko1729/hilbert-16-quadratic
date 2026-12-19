import PorticoStem261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Sprig
variable {Z Y:Plane→ℝ} {X:ℝ→ℝ} {d:Coeff} {u z:Data}
def affineL (x:ℝ) (q p:Plane):=x+wedge q p
lemma caff:ContDiff ℝ 1 (affineL x q):=by unfold affineL wedge;fun_prop
lemma daff:fderiv ℝ (affineL x q) p v=wedge q v:=by
  have h:=directional ((caff (x:=x) (q:=q)).differentiable one_ne_zero p) v
  apply h.unique
  have ex:HasDerivAt (fun x:ℝ=>(p+x • v).1) v.1 0:=(affine_start p v).fst
  have ey:HasDerivAt (fun x:ℝ=>(p+x • v).2) v.2 0:=(affine_start p v).snd
  exact (((ey.const_mul q.1).fun_sub (ex.const_mul q.2)).const_add x)
lemma lined:Stem (affineL x q):=by
  refine ⟨caff,fun p=>⟨fun _=>q,contDiff_const,fun w=>by simp [affineL,wedge];ring⟩,?_,?_⟩
  · intro p v t;rw [daff];simp [affineL,wedge,A,B];ring
  intro p v w t;simp only [daff,A,B];ring
abbrev SetUp:=Coeff×Coeff×Plane
variable {b:SetUp}
abbrev F (b:SetUp):=b.1
abbrev D (b:SetUp):=b.2.1
abbrev knot (b:SetUp):=b.2.2
def raw (Z:Plane→ℝ) (b:SetUp) (v:Plane):=
  wedge (vel (D b) (knot b)) (act (jac (F b) (knot b)) v)+
  tr (F b) (knot b)*fderiv ℝ Z (knot b) v-fderiv ℝ Z (knot b) (act (jac (F b) (knot b)) v)
def shift (Z:Plane→ℝ) (b:SetUp):Plane:=
  (-raw Z b (jac (F b) (knot b)).2/det (F b) (knot b),raw Z b (jac (F b) (knot b)).1/det (F b) (knot b))
def adjust (Z:Plane→ℝ) (b:SetUp):=Z+affineL (-Z (knot b)-wedge (shift Z b) (knot b)) (shift Z b)
lemma Stem.adjusted (h:Stem Z):Stem (adjust Z b):=h.add lined
lemma zero:adjust Z b (knot b)=0:=by simp [adjust,affineL]
lemma same (hz:Z (knot b)=0) (hv:∀v,raw Z b v=0):adjust Z b=Z:=by
  funext q;simp [adjust,affineL,hz,shift,hv,wedge]
lemma adjugate (h:Stem Z) (hd:det (F b) (knot b)≠0):raw (adjust Z b) b v=0:=by
  have expand (w:Plane):fderiv ℝ Z (knot b) w=
      w.1*fderiv ℝ Z (knot b) (1,0)+w.2*fderiv ℝ Z (knot b) (0,1):=by
    conv_lhs=>rw [show w=w.1 • (1,0)+w.2 • (0,1) by ext <;>simp]
    simp only [map_add,map_smul,smul_eq_mul]
  unfold raw adjust
  rw [fderiv_add (h.diff _) (lined.diff _),add_apply,add_apply,daff,daff]
  unfold shift raw
  rw [←trace_jac,←determinant_jac] at *
  generalize jac (F b) (knot b)=M at *
  rw [expand v,expand (act M v),expand M.1,expand M.2,expand (act M M.1),expand (act M M.2)]
  simp only [wedge,act]
  field_simp
  simp [determinant,trace,wedge];ring
lemma Stem.cont_raw (h:Stem Z):Continuous (fun z:SetUp×Plane=>raw Z z.1 z.2):=by
  have ht:=h.smooth.continuous_fderiv one_ne_zero
  unfold raw vel hom jac tr act wedge F D knot;fun_prop
lemma Stem.cont_shift (h:Stem Z) (hb:det (F b) (knot b)≠0):ContinuousAt (shift Z) b:=by
  have hj:Continuous (fun q:SetUp=>jac (F q) (knot q)):=by unfold jac F knot;fun_prop
  have hd:Continuous (fun q:SetUp=>det (F q) (knot q)):=by unfold det F knot;fun_prop
  have hc:=h.cont_raw.comp (continuous_id.prodMk hj.fst)
  have he:=h.cont_raw.comp (continuous_id.prodMk hj.snd)
  exact (he.neg.continuousAt.div hd.continuousAt hb).prodMk (hc.continuousAt.div hd.continuousAt hb)
def full (Z:Plane→ℝ) (q:(SetUp×Plane)×Plane):=
  wedge (vel (D q.1.1) q.1.2) (vel (F q.1.1) q.1.2)+tr (F q.1.1) q.1.2*
  (Z q.1.2+affineL (-Z (knot q.1.1)-wedge q.2 (knot q.1.1)) q.2 q.1.2)-
  (fderiv ℝ Z q.1.2 (vel (F q.1.1) q.1.2)+wedge q.2 (vel (F q.1.1) q.1.2))
lemma Stem.cont_full (h:Stem Z):Continuous (full Z):=by
  have hs:=h.smooth.continuous
  have ht:=h.smooth.continuous_fderiv one_ne_zero
  unfold full affineL tr vel hom wedge F D knot;fun_prop
lemma Stem.spec (h:Stem Z) (b:SetUp) (p:Plane):flux (F b) (D b) (adjust Z b) p=full Z ((b,p),shift Z b):=by
  unfold flux adjust
  rw [fderiv_add (h.diff _) (lined.diff _),add_apply,daff]
  rfl
lemma Stem.cont (h:Stem Z) (hb:det (F b) (knot b)≠0) (p:Plane):
    ContinuousAt (fun z:SetUp×Plane=>flux (F z.1) (D z.1) (adjust Z z.1) z.2) (b,p):=by
  have hr:ContinuousAt (fun z:SetUp×Plane=>shift Z z.1) (b,p):=(h.cont_shift hb).comp_of_eq continuousAt_fst rfl
  simp_rw [h.spec]
  exact h.cont_full.continuousAt.comp (continuousAt_id.prodMk hr)
end Sprig
end Chambers.Portico
