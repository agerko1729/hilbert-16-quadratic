import HingeSharp261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
open Rock.Marina (Sharp)
def Same (f g:Coeff):=∀v,hom f v 0=hom g v 0
def Light (f:Coeff):=∀g,Same f g→Patch g→g∈U
theorem Same.push {b c:Coeff} (h:Same f g) (hb:Pushes M u f b) (hc:Pushes M u g c):Same b c:=by
  intro v
  rw [←act_inv M v hb.nonsingular,hb.boundary,hc.boundary,h]
theorem Light.pull (he:Light g) (h:Pushes M u f g) (hd:0<determinant M):Light f:=by
  intro k hk hm
  have ha:=change_spec M u k hd.ne'
  exact ha.regular.mp (he _ (hk.push h ha) (hm.push ha hd))
theorem Light.push (he:Light f) (h:Pushes M u f g) (hd:0<determinant M):Light g:=
  he.pull h.inverse (det_inv_pos hd)
theorem Same.coeffs (h:Same f g):f 3=g 3 ∧ f 4=g 4 ∧ f 5=g 5 ∧ f 9=g 9 ∧ f 10=g 10 ∧ f 11=g 11:=by
  have a:=h (1,0)
  have b:=h (0,1)
  have c:=h (1,1)
  simp [hom,Prod.ext_iff] at a b c
  exact ⟨a.1,by linarith only [a.1,b.1,c.1],b.1,a.2,by linarith only [a.2,b.2,c.2],b.2⟩
theorem light (hs:Strict p):Light p.make:=by
  intro g hg hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=hg.coeffs
  have ha:=Rock.extract (f:=g) ⟨h₄.symm,h₅.symm,h₆.symm⟩
  have hd:0<determinant Id2:=by norm_num [Affine.determinant,Id2,Affine.wedge]
  apply ha.regular.mp
  apply (hp.push ha hd).sharp
  change Sharp (g 3) (g 4) (g 5)
  rw [←h₁,←h₂,←h₃]
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩
theorem back_near (h:Pushes M u f g):
    Tendsto (change (inv M) (-act (inv M) u)) (𝓝 g) (𝓝 f):=by
  have ha:=h.inverse
  have hb:=ha.unique (change_spec _ _ _ ha.nonsingular)
  rw [hb]
  exact (change_cont continuous_const continuous_const continuous_id (fun _=>ha.nonsingular)).tendsto _
theorem Patch.light (h:Patch f):∃ᶠg in 𝓝 f,Light g:=by
  obtain ⟨m,he,hs,hn⟩:=h
  obtain ⟨p,⟨M,u,ha,hd⟩,hp⟩:=least hs.1
  have hv:=zero_push ha he
  have hy:=(hs.2.2.1.push ha hd).height
  have hr:=hp.proper (hs.2.1.trans_eq (ha.eigenvalues m).1.symm).ne' (mark ((hn.push ha).me hv))
  apply (back_near ha).frequently
  apply (tend hv).fst_nhds.frequently
  exact (hr.move hy).frequently.mono (fun t ht=>(Hinge.light ht).push (change_spec _ _ _ ha.inverse.nonsingular) (det_inv_pos hd))

end Chambers.Hinge
