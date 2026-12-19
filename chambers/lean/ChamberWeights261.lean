import ChamberShell261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine
namespace ByCount
variable {s:ℝ} {Q:ℕ∞×ℕ∞→Prop} {n:ℕ∞}

abbrev Source (n:ℕ∞):=none n ⊕ ((Bool×Bool)×Both equalCounts n) ⊕ (Bool×Both unequalCounts n)
def wrap:Source n → Expansion
  | .inl a => .inl a
  | .inr (.inl (b,c)) => .inr (.inl (b,out c))
  | .inr (.inr (b,c)) => .inr (.inr (b,out c))
theorem wrap_inj:Injective (wrap (n:=n)):=by
  rintro (x|⟨a,x⟩|⟨a,x⟩) (y|⟨b,y⟩|⟨b,y⟩) h <;>
    simp only [wrap,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq] at *
  · exact Subtype.ext h
  · exact ⟨h.1,out_inj h.2⟩
  exact ⟨h.1,out_inj h.2⟩
theorem wrap_ok (c:Source n):expand (wrap c)∈countComponents n:=by
  rcases c with c|⟨b,c⟩|⟨b,c⟩
  ·exact (empty_mk c.val).mpr c.2
  ·exact out_ok b c
  exact out_ok (b,b) c
def put (c:Source n):countComponents n:=⟨expand (wrap c),wrap_ok c⟩
theorem complete:Bijective (put (n:=n)):=by
  refine ⟨fun _ _ h=>wrap_inj (chamberExpansion.injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨c,hc⟩
  obtain ⟨y,rfl⟩:=expand_surjective c
  rcases y with y|⟨b,y⟩|⟨b,y⟩
  · exact ⟨.inl ⟨y,(empty_mk y).mp hc⟩,rfl⟩
  · obtain ⟨x,rfl⟩:=out_cover b y hc
    exact ⟨.inr (.inl (b,x)),rfl⟩
  obtain ⟨x,rfl⟩:=out_cover (b,b) y hc
  exact ⟨.inr (.inr (b,x)),rfl⟩
theorem weighted (n:ℕ∞):Cardinal.mk (countComponents n)=Cardinal.mk (none n)+
    4*(block 1 equalCounts n+block (-1) equalCounts n)+2*(block 1 unequalCounts n+block (-1) unequalCounts n):=by
  rw [←Cardinal.mk_congr (Equiv.ofBijective put complete)]
  unfold Source Both block
  simp only [Cardinal.mk_prod,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_bool]
  rw [show (4:Cardinal)=2*2 by norm_num,add_assoc]

theorem empty:Cardinal.mk (none 0)=countEmpty:=by
  have he:none 0=univ:=by ext x;simp [none]
  rw [he,Cardinal.mk_univ];rfl
theorem occupied (h:n≠0):Cardinal.mk (none n)=0:=by
  have he:none n=∅:=by ext x;simp [none,h.symm]
  simp [he]
end ByCount

end Chambers
